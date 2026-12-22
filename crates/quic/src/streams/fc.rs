//! STREAM flow control and final size above `RecvStream` (RFC 9000 §4.1, §4.5): the connection credit every stream
//! consumed (`conn_credit`), the limits we sent (`credits_sent`: what `poll_frames` returned is what is enforced), and
//! the two directions between a violation and the error `Streams` raises (`theorem_stream_fc`).
use super::*;

verus! {

/// Every stream id is below this.
pub open spec fn id_space() -> nat {
    0x1_0000_0000_0000_0000
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-19.9
//# All data sent in STREAM frames counts toward this limit.  The sum of
//# the final sizes on all streams -- including streams in terminal states
//# -- MUST NOT exceed the value advertised by a receiver.
/// The flow control credit the streams of id below `n` consumed, given each one's inputs `tr`: the sum of their final
/// sizes, else of their largest received offsets (`credit_before`, §4.5, §19.9), terminal and removed streams included.
pub open spec fn credit_sum(tr: spec_fn(u64) -> Seq<SpecRecvIn>, n: nat) -> nat
    decreases n,
{
    if n == 0 {
        0
    } else {
        credit_sum(tr, (n - 1) as nat) + credit_before(tr((n - 1) as u64))
    }
}

/// The inputs recorded in `rtr` for stream `j`: none before it opens.
spec fn rec_in(rtr: Map<u64, Seq<SpecRecvIn>>) -> spec_fn(u64) -> Seq<SpecRecvIn> {
    |j: u64|
        if rtr.contains_key(j) {
            rtr[j]
        } else {
            Seq::empty()
        }
}

/// `Streams::wf`'s anchor of the connection-level receive count (§4.5): it is the credit all streams consumed, removed
/// ones included, read off the frames received.
#[verifier::opaque]
pub(super) closed spec fn wf_credit(rtr: Map<u64, Seq<SpecRecvIn>>, conn_counted: nat) -> bool {
    conn_counted == credit_sum(rec_in(rtr), id_space())
}

/// `b` is `a` but for stream `x`: the sums differ by its credit.
proof fn lemma_credit_sum_at(a: spec_fn(u64) -> Seq<SpecRecvIn>, b: spec_fn(u64) -> Seq<SpecRecvIn>, x: u64, n: nat)
    requires
        n <= id_space(),
        forall|j: u64| j != x ==> #[trigger] b(j) == a(j),
    ensures
        credit_sum(b, n) + (if x < n {
            credit_before(a(x))
        } else {
            0
        }) == credit_sum(a, n) + (if x < n {
            credit_before(b(x))
        } else {
            0
        }),
    decreases n,
{
    if n > 0 {
        lemma_credit_sum_at(a, b, x, (n - 1) as nat);
        let j = (n - 1) as u64;
        if j != x {
            assert(b(j) == a(j));
        }
    }
}

/// Every stream's term is within the sum.
proof fn lemma_credit_sum_ge(a: spec_fn(u64) -> Seq<SpecRecvIn>, x: u64, n: nat)
    requires
        x < n <= id_space(),
    ensures
        credit_before(a(x)) <= credit_sum(a, n),
    decreases n,
{
    if x < n - 1 {
        lemma_credit_sum_ge(a, x, (n - 1) as nat);
    } else {
        assert((n - 1) as u64 == x);
    }
}

proof fn lemma_credit_sum_zero(a: spec_fn(u64) -> Seq<SpecRecvIn>, n: nat)
    requires
        n <= id_space(),
        forall|j: u64| #[trigger] a(j) == Seq::<SpecRecvIn>::empty(),
    ensures
        credit_sum(a, n) == 0,
    decreases n,
{
    if n > 0 {
        lemma_credit_sum_zero(a, (n - 1) as nat);
        reveal(credit_before);
        assert(a((n - 1) as u64) == Seq::<SpecRecvIn>::empty());
        reveal_with_fuel(rfc_final_size, 1);
        reveal_with_fuel(stream_frames, 1);
        reveal_with_fuel(largest_received_offset, 1);
    }
}

/// No stream opened: nothing counted.
pub(super) proof fn lemma_wf_credit_new()
    ensures
        wf_credit(Map::empty(), 0),
{
    reveal(wf_credit);
    lemma_credit_sum_zero(rec_in(Map::empty()), id_space());
}

/// A stream opens with no input: nothing more is counted.
pub(super) proof fn lemma_wf_credit_open(rtr: Map<u64, Seq<SpecRecvIn>>, x: u64, c: nat)
    requires
        wf_credit(rtr, c),
        !rtr.contains_key(x),
    ensures
        wf_credit(rtr.insert(x, Seq::empty()), c),
{
    reveal(wf_credit);
    lemma_credit_sum_at(rec_in(rtr), rec_in(rtr.insert(x, Seq::empty())), x, id_space());
}

/// Stream `x`'s receiving part moved from `r0` to `r1`: the count moves by what `r1` counts past `r0`.
pub(super) proof fn lemma_wf_credit_step(rtr: Map<u64, Seq<SpecRecvIn>>, x: u64, r0: RecvStream, r1: RecvStream, c0: nat, c1: nat)
    requires
        wf_credit(rtr, c0),
        rtr.contains_key(x),
        rtr[x] == r0.trace(),
        r0.wf(),
        r1.wf(),
        c1 + counted(r0.rfc()) == c0 + counted(r1.rfc()),
    ensures
        wf_credit(rtr.insert(x, r1.trace()), c1),
{
    reveal(wf_credit);
    r0.lemma_wf();
    r1.lemma_wf();
    lemma_recv_anchor(r0.id_spec(), r0.window_spec(), r0.trace());
    lemma_recv_anchor(r1.id_spec(), r1.window_spec(), r1.trace());
    lemma_credit_sum_at(rec_in(rtr), rec_in(rtr.insert(x, r1.trace())), x, id_space());
}

// ---- The limits we sent ----

/// The largest maximum data we sent (§19.9): `m` before the frames `fs`, or a MAX_DATA value among them.
pub open spec fn max_data_after(m: u64, fs: Seq<SpecFrame>) -> u64
    decreases fs.len(),
{
    if fs.len() == 0 {
        m
    } else {
        let p = max_data_after(m, fs.drop_last());
        match fs.last() {
            SpecFrame::MaxData(v) => if v > p {
                v
            } else {
                p
            },
            _ => p,
        }
    }
}

/// The largest maximum stream data we sent for stream `j` (§19.10): `m` before the frames `fs`, or a MAX_STREAM_DATA
/// value for `j` among them.
pub open spec fn max_stream_data_after(j: u64, m: nat, fs: Seq<SpecFrame>) -> nat
    decreases fs.len(),
{
    if fs.len() == 0 {
        m
    } else {
        let p = max_stream_data_after(j, m, fs.drop_last());
        match fs.last() {
            SpecFrame::MaxStreamData { stream_id, max } => if stream_id == j && max > p {
                max as nat
            } else {
                p
            },
            _ => p,
        }
    }
}

/// From `s0` to `s1` the frames `fs` were returned to be sent, and the limits enforced moved exactly to what they
/// advertise: the connection's to the largest MAX_DATA, each stream's to its largest MAX_STREAM_DATA. No limit is
/// enforced before its frame is returned, and none returned is not enforced.
#[verifier::opaque]
pub open spec fn credits_sent(s0: Streams, s1: Streams, fs: Seq<SpecFrame>) -> bool {
    &&& s1.conn_recv_spec().limit_spec() == max_data_after(s0.conn_recv_spec().limit_spec(), fs)
    &&& forall|j: u64| #[trigger]
        s1.rx_spec(j).limit == max_stream_data_after(j, s0.rx_spec(j).limit, fs)
}

/// `credits_sent` for `poll_frames`'s output `out` from index `n` on.
#[verifier::opaque]
pub(super) open spec fn credit_tx(s0: Streams, s: Streams, n: int, out: Seq<Frame>) -> bool {
    credits_sent(s0, s, frames_view(out.skip(n)))
}

/// Nothing returned, nothing moved.
pub(super) proof fn lemma_credit_tx_none(s: Streams, n: int, out: Seq<Frame>)
    requires
        n == out.len(),
    ensures
        credit_tx(s, s, n, out),
{
    reveal(credit_tx);
    reveal(credits_sent);
    assert(frames_view(out.skip(n)) =~= Seq::<SpecFrame>::empty());
}

/// `credit_tx` at the end of `poll_frames`.
pub(super) proof fn lemma_credit_tx_final(s0: Streams, s: Streams, n: int, out: Seq<Frame>)
    requires
        credit_tx(s0, s, n, out),
    ensures
        credits_sent(s0, s, frames_view(out.skip(n))),
{
    reveal(credit_tx);
}

/// Same limits, and the frames of `o2` past `o1` advertise none.
pub(super) proof fn lemma_credit_tx_other(s0: Streams, s1: Streams, s2: Streams, n: int, o1: Seq<Frame>, o2: Seq<Frame>)
    requires
        credit_tx(s0, s1, n, o1),
        0 <= n <= o1.len() <= o2.len(),
        o2.subrange(0, o1.len() as int) == o1,
        s2.conn_recv_spec().limit_spec() == s1.conn_recv_spec().limit_spec(),
        forall|j: u64| #[trigger] s2.rx_spec(j).limit == s1.rx_spec(j).limit,
        forall|k: int|
            o1.len() <= k < o2.len() ==> !((#[trigger] o2[k])@ is MaxData) && !(o2[k]@ is MaxStreamData),
    ensures
        credit_tx(s0, s2, n, o2),
    decreases o2.len(),
{
    if o2.len() == o1.len() {
        assert(o2 =~= o2.subrange(0, o1.len() as int));
        reveal(credit_tx);
    reveal(credits_sent);
    } else {
        let p = o2.drop_last();
        assert(p.subrange(0, o1.len() as int) =~= o2.subrange(0, o1.len() as int));
        assert forall|k: int| o1.len() <= k < p.len() implies !((#[trigger] p[k])@ is MaxData) && !(p[k]@ is MaxStreamData) by {
            assert(p[k] == o2[k]);
        }
        lemma_credit_tx_other(s0, s1, s2, n, o1, p);
        assert(o2 =~= p.push(o2.last()));
        assert(o2[o2.len() - 1] == o2.last());
        lemma_credit_tx_push(s0, s2, s2, n, p, o2.last());
    }
}

/// One more frame returned: the limits it advertises, if it does, are enforced.
pub(super) proof fn lemma_credit_tx_push(s0: Streams, s1: Streams, s2: Streams, n: int, o: Seq<Frame>, f: Frame)
    requires
        credit_tx(s0, s1, n, o),
        0 <= n <= o.len(),
        f@ matches SpecFrame::MaxData(v) ==> s1.conn_recv_spec().limit_spec() <= v && s2.conn_recv_spec().limit_spec() == v,
        !(f@ is MaxData) ==> s2.conn_recv_spec().limit_spec() == s1.conn_recv_spec().limit_spec(),
        forall|j: u64| #[trigger]
            s2.rx_spec(j).limit == match f@ {
                SpecFrame::MaxStreamData { stream_id, max } => if stream_id == j && max > s1.rx_spec(j).limit {
                    max as nat
                } else {
                    s1.rx_spec(j).limit
                },
                _ => s1.rx_spec(j).limit,
            },
    ensures
        credit_tx(s0, s2, n, o.push(f)),
{
    reveal(credit_tx);
    reveal(credits_sent);
    let a = frames_view(o.skip(n));
    let b = frames_view(o.push(f).skip(n));
    assert(b =~= a.push(f@));
    assert(b.drop_last() =~= a);
}

/// `credits_sent` reads only the enforced limits.
pub(super) proof fn lemma_credits_sent_same(s0: Streams, s1: Streams, s2: Streams, fs: Seq<SpecFrame>)
    requires
        credits_sent(s0, s1, fs),
        s2.conn_recv_spec().limit_spec() == s1.conn_recv_spec().limit_spec(),
        forall|j: u64| #[trigger] s2.rx_spec(j).limit == s1.rx_spec(j).limit,
    ensures
        credits_sent(s0, s2, fs),
{
    reveal(credit_tx);
    reveal(credits_sent);
}

// ---- Violation and error, both ways ----

/// The offset a STREAM or RESET_STREAM frame claims for its stream: the offset plus the length, or the Final Size.
pub open spec fn frame_end(f: SpecFrame) -> nat {
    match f {
        SpecFrame::Stream { offset, data, .. } => (offset + data.len()) as nat,
        SpecFrame::ResetStream { final_size, .. } => final_size as nat,
        _ => 0,
    }
}

/// The frame carries its stream's final size (§4.5): a STREAM frame with a FIN, or a RESET_STREAM frame.
pub open spec fn frame_final(f: SpecFrame) -> bool {
    match f {
        SpecFrame::Stream { fin, .. } => fin,
        SpecFrame::ResetStream { .. } => true,
        _ => false,
    }
}

/// The two directions between a violation and the error for the STREAM or RESET_STREAM frame `f` received in `s`, its
/// result `r`: an error has its violation; a final-size violation is FINAL_SIZE_ERROR; any other violation of a limit
/// we sent is FLOW_CONTROL_ERROR (with both, §11 lets either code stand).
pub open spec fn stream_fc_post(s: Streams, f: SpecFrame, r: Result<(), u64>) -> bool {
    let id = frame_stream_id(f)->0;
    &&& r matches Err(c) ==> (c == FINAL_SIZE_ERROR && s.final_size_bad(id, f)) || (c == FLOW_CONTROL_ERROR
        && s.flow_bad(id, f))
    &&& s.final_size_bad(id, f) ==> r == Err::<(), u64>(FINAL_SIZE_ERROR)
    &&& (s.flow_bad(id, f) && !s.final_size_bad(id, f)) ==> r == Err::<(), u64>(FLOW_CONTROL_ERROR)
}

impl Streams {
    /// The flow control credit consumed on the connection: over every stream, its final size once known, else its
    /// largest received offset (§4.5, §19.9).
    pub open spec fn conn_credit(&self) -> nat {
        credit_sum(|j: u64| self.rx_trace(j), id_space())
    }

    /// `conn_credit` once the STREAM or RESET_STREAM frame `f` on stream `id` is received: `id`'s term replaced.
    pub open spec fn conn_credit_with(&self, id: u64, f: SpecFrame) -> int {
        self.conn_credit() - credit_before(self.rx_trace(id)) + crate::recv_stream::credit_after(
            self.rx_trace(id),
            frame_end(f),
            frame_final(f),
        )
    }

    /// The frame `f` on stream `id` is a final-size error (§4.5, §20.1), judged on the frames received.
    pub open spec fn final_size_bad(&self, id: u64, f: SpecFrame) -> bool {
        final_size_trigger(self.rx_trace(id), frame_end(f), frame_final(f))
    }

    /// The frame `f` on stream `id` exceeds a limit we sent (§4.1): the largest maximum stream data sent for `id`
    /// (§19.10), or, over all streams, the largest maximum data sent (§19.9).
    pub open spec fn flow_bad(&self, id: u64, f: SpecFrame) -> bool {
        ||| frame_end(f) > limit_sent(self.rx_window(id), self.rx_trace(id))
        ||| self.conn_credit_with(id, f) > self.conn_recv_spec().limit_spec()
    }

    /// The STREAM or RESET_STREAM frame `f` reaches a receiving part: its stream passes the direction, creation and
    /// limit table, and is not removed (§4.5: "Generating these errors is not mandatory" for closed streams).
    pub open spec fn fc_judged(&self, f: SpecFrame) -> bool {
        &&& frame_recv_in(f) is Some
        &&& rfc_stream_frame_check(self.ids_spec(), f) is None
        &&& !self.is_removed(frame_stream_id(f)->0)
    }

    /// What the connection's credit count is: the sum over the streams, and what is left of the MAX_DATA sent.
    pub proof fn lemma_conn_credit(&self)
        requires
            self.wf(),
        ensures
            self.conn_counted_spec() == self.conn_credit(),
            self.conn_room() == self.conn_recv_spec().limit_spec() - self.conn_credit(),
            self.conn_room() >= 0,
            forall|id: u64| credit_before(#[trigger] self.rx_trace(id)) <= self.conn_credit(),
    {
        reveal(wf_credit);
        reveal(wf_flow);
        let a = rec_in(self.rtr@);
        let b = |j: u64| self.rx_trace(j);
        assert(a =~= b);
        assert forall|id: u64| credit_before(#[trigger] self.rx_trace(id)) <= self.conn_credit() by {
            lemma_credit_sum_ge(b, id, id_space());
        }
    }

    /// A stream not removed has met no error.
    proof fn lemma_no_err(&self, id: u64)
        requires
            self.wf(),
            !self.is_removed(id),
        ensures
            self.rx_spec(id).err is None,
    {
        reveal(wf_entries);
        if self.rtr@.contains_key(id) {
            assert(has_id(self.entries@, id));
            let k = choose|k: int| 0 <= k < self.entries@.len() && (#[trigger] self.entries@[k]).id == id;
            assert(entry_ok(self.entries@[k], self.rx_bidi, self.rx_uni));
            reveal(wf_limits);
            self.ids.lemma_wf();
            assert(self.ids.peer_created_spec(id) && (id % 4 == 0 || id % 4 == 2));
            assert(self.rx_trace(id) == self.entries@[k].recv->0.trace());
            self.entries@[k].recv->0.lemma_wf();
        }
    }

    /// `recv_allowed_err`'s reasons are the RFC's triggers over the connection (§4.1, §4.5), so a judged frame with one
    /// always fails (`theorem_stream_fc`).
    pub proof fn lemma_recv_allowed_fails(&self, f: SpecFrame, c: u64)
        requires
            self.wf(),
            self.fc_judged(f),
            recv_allowed_err(
                self.rx_window(frame_stream_id(f)->0),
                self.rx_trace(frame_stream_id(f)->0),
                frame_end(f),
                0,
                frame_final(f),
                self.conn_room() as nat,
                c,
            ),
        ensures
            rx_outcome(*self, f) is Err,
    {
        self.lemma_conn_credit();
        self.theorem_stream_fc(f);
        reveal(flow_trigger);
        reveal(recv_allowed_err);
    }

    /// Rule 5 for the receive path: an error `rx_outcome` gives is one `recv_allowed_err` allows the frame, a RESET_STREAM
    /// judged as a FIN at its Final Size.
    pub proof fn lemma_rx_outcome_err(&self, f: SpecFrame)
        requires
            self.wf(),
        ensures
            rx_outcome(*self, f) matches Err(c) ==> frame_stream_id(f) matches Some(id) && recv_allowed_err(
                self.rx_window(id),
                self.rx_trace(id),
                frame_end(f),
                0,
                frame_final(f),
                self.conn_room() as nat,
                c,
            ),
    {
        if rx_outcome(*self, f) is Err {
            let id = frame_stream_id(f)->0;
            let w = self.rx_window(id);
            let t = self.rx_trace(id);
            let room = self.conn_room() as nat;
            self.lemma_conn_credit();
            self.lemma_no_err(id);
            lemma_recv_push(id, w, t, frame_recv_in(f)->0);
            reveal(recv_allowed_err);
            match f {
                SpecFrame::Stream { offset, data, fin, .. } => {
                    lemma_recv_err_rfc(id, w, t, offset as nat, data, fin, room);
                },
                SpecFrame::ResetStream { error_code, final_size, .. } => {
                    lemma_reset_err_rfc(id, w, t, error_code, final_size as nat, room);
                },
                _ => {},
            }
        }
    }

    /// STREAM flow control and final size, both ways (§4.1, §4.5, §19.9, §19.10): a STREAM or RESET_STREAM frame that
    /// reaches a receiving part (`fc_judged`) fails only if it breaks the final size or a limit we sent, with that
    /// error's code; one that breaks the final size always fails with FINAL_SIZE_ERROR, and any other that exceeds a
    /// limit always fails with FLOW_CONTROL_ERROR.
    pub proof fn theorem_stream_fc(&self, f: SpecFrame)
        requires
            self.wf(),
            self.fc_judged(f),
        ensures
            stream_fc_post(*self, f, rx_outcome(*self, f)),
    {
        let id = frame_stream_id(f)->0;
        let w = self.rx_window(id);
        let t = self.rx_trace(id);
        let room = self.conn_room() as nat;
        self.lemma_conn_credit();
        self.lemma_no_err(id);
        lemma_recv_push(id, w, t, frame_recv_in(f)->0);
        reveal(flow_trigger);
        reveal(recv_allowed_err);
        match f {
            SpecFrame::Stream { offset, data, fin, .. } => {
                lemma_recv_err_rfc(id, w, t, offset as nat, data, fin, room);
            },
            SpecFrame::ResetStream { error_code, final_size, .. } => {
                lemma_reset_err_rfc(id, w, t, error_code, final_size as nat, room);
            },
            _ => {},
        }
    }
}

} // verus!
