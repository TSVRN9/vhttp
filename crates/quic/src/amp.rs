//! The anti-amplification budget (RFC 9000 §8.1): before the client's address is validated,
//! a server sends at most three times the bytes it has received. The ghost trace records
//! every receive, send and validation; `amp_ok` holds at every prefix of it. Sans-IO: the
//! shell reports datagram sizes, 3d2 gates every send on `budget`.
use vstd::prelude::*;

verus! {

/// One event of a path (`api_spec/path_run.rs` folds them; the amplification limit reads the first four).
pub enum AmpEv {
    /// A datagram of this many bytes was received and attributed to the connection.
    Recv(nat),
    /// This many bytes were sent.
    Sent(nat),
    /// The handshake validated the client's address (§8.1).
    Validated,
    /// A PATH_RESPONSE with this data answered the path's challenge: the address is validated (§8.2.3).
    Answered([u8; 8]),
    /// A PATH_CHALLENGE with this data arrived on the path.
    Challenged([u8; 8]),
    /// A PATH_RESPONSE with this data went out on the path.
    Echoed([u8; 8]),
    /// A validation of the path started with this data, drawn at `now`.
    Started { data: [u8; 8], now: u64 },
    /// Its PATH_CHALLENGE went out at `now`, `padded` in a datagram of at least 1200 bytes, to be waited for three times `pto_us` (§8.2.4).
    Asked { data: [u8; 8], padded: bool, now: u64, pto_us: u64 },
    /// It was given up at `now`, `pto_us` being the PTO then (§8.2.4).
    Expired { now: u64, pto_us: u64 },
    /// A packet processed came on the path under this connection ID of ours (§9.5).
    Used(Seq<u8>),
}

pub open spec fn recv_sum(t: Seq<AmpEv>) -> nat
    decreases t.len(),
{
    if t.len() == 0 {
        0
    } else {
        recv_sum(t.drop_last()) + match t.last() {
            AmpEv::Recv(n) => n,
            _ => 0,
        }
    }
}

pub open spec fn sent_sum(t: Seq<AmpEv>) -> nat
    decreases t.len(),
{
    if t.len() == 0 {
        0
    } else {
        sent_sum(t.drop_last()) + match t.last() {
            AmpEv::Sent(n) => n,
            _ => 0,
        }
    }
}

pub open spec fn validated_in(t: Seq<AmpEv>) -> bool
    decreases t.len(),
{
    t.len() > 0 && (t.last() is Validated || t.last() is Answered || validated_in(t.drop_last()))
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.1
//# Prior to validating the client address, servers MUST NOT send more
//# than three times as many bytes as the number of bytes they have
//# received.
//= https://www.rfc-editor.org/rfc/rfc9000#section-8
//# Therefore, after receiving packets from an address that is not yet
//# validated, an endpoint MUST limit the amount of data it sends to the
//# unvalidated address to three times the amount of data received from
//# that address.
/// §8.1 at every point of the trace: until validation, sent ≤ 3 × received.
pub open spec fn amp_ok(t: Seq<AmpEv>) -> bool {
    forall|i: int|
        #![trigger t.take(i)]
        0 <= i <= t.len() && !validated_in(t.take(i)) ==> sent_sum(t.take(i)) <= 3 * recv_sum(
            t.take(i),
        )
}

/// A validation is never undone: what goes on from a history that has one has it.
pub proof fn lemma_valid_grew(a: Seq<AmpEv>, b: Seq<AmpEv>)
    requires
        validated_in(a),
        a.len() <= b.len(),
        forall|i: int| 0 <= i < a.len() ==> #[trigger] b[i] == a[i],
    ensures
        validated_in(b),
    decreases a.len(), b.len(),
{
    if b.len() > a.len() {
        lemma_valid_grew(a, b.drop_last());
    } else {
        assert(a =~= b);
    }
}

/// A send made before any receive is not excused by a later validation: `amp_ok` judges
/// every prefix, not only the whole trace.
pub proof fn lemma_amp_ok_prefixes()
    ensures
        !amp_ok(seq![AmpEv::Sent(1), AmpEv::Validated]),
{
    let t = seq![AmpEv::Sent(1), AmpEv::Validated];
    let p = t.take(1);
    assert(p =~= seq![AmpEv::Sent(1)]);
    assert(p.drop_last() =~= Seq::<AmpEv>::empty());
    assert(p.last() == AmpEv::Sent(1));
    assert(!validated_in(Seq::<AmpEv>::empty()));
    assert(sent_sum(Seq::<AmpEv>::empty()) == 0);
    assert(recv_sum(Seq::<AmpEv>::empty()) == 0);
    assert(!validated_in(p));
    assert(sent_sum(p) == 1);
    assert(recv_sum(p) == 0);
}

/// `amp_ok` extends to `t.push(e)` when the whole new trace satisfies it.
pub proof fn lemma_amp_push(t: Seq<AmpEv>, e: AmpEv)
    requires
        amp_ok(t),
        !validated_in(t.push(e)) ==> sent_sum(t.push(e)) <= 3 * recv_sum(t.push(e)),
    ensures
        amp_ok(t.push(e)),
{
    let u = t.push(e);
    assert forall|i: int|
        #![trigger u.take(i)]
        0 <= i <= u.len() && !validated_in(u.take(i)) implies sent_sum(u.take(i)) <= 3 * recv_sum(
        u.take(i),
    ) by {
        if i <= t.len() {
            assert(u.take(i) =~= t.take(i));
            // The old prefix, which only `amp_ok`'s every-prefix form provides.
            assert(sent_sum(t.take(i)) <= 3 * recv_sum(t.take(i)));
        } else {
            assert(u.take(i) =~= u);
        }
    }
}

/// §8.1 lets something go to the address: it is validated, or was sent less than three times what came from it.
pub open spec fn has_room(t: Seq<AmpEv>) -> bool {
    validated_in(t) || sent_sum(t) < 3 * recv_sum(t)
}

/// §8.1 lets no datagram of `n` bytes go: the address is not validated, and that would be more than three times what came from it (or
/// more than the counter of what went there holds, 2^64 bytes).
pub open spec fn lacks_room(t: Seq<AmpEv>, n: nat) -> bool {
    !validated_in(t) && (3 * recv_sum(t) < sent_sum(t) + n || sent_sum(t) + n > u64::MAX)
}

/// Events that receive and send nothing and validate nothing leave the room as it is.
pub proof fn lemma_room_still(a: Seq<AmpEv>, b: Seq<AmpEv>)
    requires
        a.len() <= b.len(),
        forall|i: int| 0 <= i < a.len() ==> #[trigger] b[i] == a[i],
        forall|i: int| a.len() <= i < b.len() ==> (#[trigger] b[i]) is Expired || b[i] is Started,
    ensures
        has_room(b) == has_room(a),
        recv_sum(b) == recv_sum(a) && sent_sum(b) == sent_sum(a) && validated_in(b) == validated_in(a),
    decreases b.len(),
{
    if a.len() == b.len() {
        assert(a =~= b);
    } else {
        assert(b.last() is Expired || b.last() is Started);
        lemma_room_still(a, b.drop_last());
    }
}

/// The amplification state of one connection. `sent` is counted until the address is validated: after that nothing limits it.
pub struct AmpBudget {
    recv: u64,
    sent: u64,
    validated: bool,
    trace: Ghost<Seq<AmpEv>>,
}

impl AmpBudget {
    /// What dropping it visits and frees, a term per buffer (no `..`: a new field fails to compile until it has one):
    /// none.
    pub closed spec fn drop_work(&self) -> nat {
        let AmpBudget { recv: _, sent: _, validated: _, trace: _ } = *self;
        0
    }

    pub proof fn lemma_drop_work(&self)
        ensures
            self.drop_work() == 0,
    {
    }

    pub closed spec fn wf(&self) -> bool {
        &&& amp_ok(self.trace@)
        &&& self.recv as nat == if recv_sum(self.trace@) > u64::MAX {
            u64::MAX as nat
        } else {
            recv_sum(self.trace@)
        }
        // counted until the address is validated, which no later send takes back
        &&& !self.validated ==> self.sent as nat == sent_sum(self.trace@)
        &&& self.validated == validated_in(self.trace@)
    }

    pub closed spec fn trace(&self) -> Seq<AmpEv> {
        self.trace@
    }

    /// No limit once validated, however much was sent; before, `min(3·recv - sent, u64::MAX - sent)`.
    pub closed spec fn budget_spec(&self) -> u64 {
        if self.validated {
            u64::MAX
        } else {
            let room = u64::MAX - self.sent;
            let three = 3 * self.recv - self.sent;
            if three < room {
                three as u64
            } else {
                room as u64
            }
        }
    }

    /// §8.1 limits what goes to an address only until it is validated.
    pub proof fn lemma_budget_valid(&self)
        requires
            self.wf(),
            validated_in(self.trace()),
        ensures
            self.budget_spec() == u64::MAX,
    {
    }

    /// Before validation, bytes received and not yet spent threefold leave a budget (`budget_spec` at its definition).
    pub proof fn lemma_budget_open(&self)
        requires
            self.wf(),
            !validated_in(self.trace()),
            sent_sum(self.trace()) < 3 * recv_sum(self.trace()),
            recv_sum(self.trace()) <= u64::MAX / 4,
        ensures
            self.budget_spec() > 0,
            self.budget_spec() == 3 * recv_sum(self.trace()) - sent_sum(self.trace()),
    {
    }

    /// Before validation the budget is what three times the bytes received leave of those sent, in the counters' range.
    pub proof fn lemma_budget_is(&self)
        requires
            self.wf(),
            !validated_in(self.trace()),
        ensures
            self.budget_spec() == 3 * recv_sum(self.trace()) - sent_sum(self.trace()) || self.budget_spec() == u64::MAX - sent_sum(self.trace()),
    {
        assert(self.trace@.take(self.trace@.len() as int) =~= self.trace@);
    }

    /// The budget is what the history leaves: two budgets with one history are equal.
    pub proof fn lemma_budget_of_trace(&self, o: &AmpBudget)
        requires
            self.wf(),
            o.wf(),
            self.trace() == o.trace(),
        ensures
            self.budget_spec() == o.budget_spec(),
    {
    }

    /// Once the address is validated the budget holds nothing back.
    pub proof fn lemma_budget_free(&self)
        requires
            self.wf(),
            validated_in(self.trace()),
        ensures
            self.budget_spec() == u64::MAX,
    {
    }

    /// A budget is room by the history.
    pub proof fn lemma_budget_room(&self)
        requires
            self.wf(),
            self.budget_spec() > 0,
        ensures
            has_room(self.trace()),
    {
        assert(self.trace@.take(self.trace@.len() as int) =~= self.trace@);
    }

    /// A budget under `n` is no room for `n`, by the history.
    pub proof fn lemma_budget_lacks(&self, n: nat)
        requires
            self.wf(),
            self.budget_spec() < n <= u64::MAX,
        ensures
            lacks_room(self.trace(), n),
    {
    }

    pub fn new() -> (r: AmpBudget)
        ensures
            r.wf(),
            r.trace() == Seq::<AmpEv>::empty(),
            amp_ok(r.trace()),
            r.budget_spec() == 0,
    {
        let r = AmpBudget { recv: 0, sent: 0, validated: false, trace: Ghost(Seq::empty()) };
        proof {
            assert forall|i: int|
                #![trigger r.trace@.take(i)]
                0 <= i <= r.trace@.len() implies r.trace@.take(i) =~= Seq::<AmpEv>::empty() by {}
        }
        r
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-8.1
    //# For the purposes of
    //# avoiding amplification prior to address validation, servers MUST
    //# count all of the payload bytes received in datagrams that are
    //# uniquely attributed to a single connection.
    /// A datagram of `n` bytes attributed to this connection (3d2 calls it for every one,
    /// processed or discarded). The count saturates at `u64::MAX`.
    pub fn on_recv(&mut self, n: u64)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).trace() == old(self).trace().push(AmpEv::Recv(n as nat)),
            amp_ok(final(self).trace()),
    {
        let ghost t = self.trace@;
        proof {
            assert(t.take(t.len() as int) =~= t);
        }
        self.recv = self.recv.saturating_add(n);
        self.trace = Ghost(t.push(AmpEv::Recv(n as nat)));
        proof {
            let u = t.push(AmpEv::Recv(n as nat));
            assert(u.drop_last() =~= t);
            lemma_amp_push(t, AmpEv::Recv(n as nat));
        }
    }

    /// Nothing went to the address yet; asked while §8.1 limits what may.
    pub fn unsent(&self) -> (b: bool)
        requires
            self.wf(),
        ensures
            self.budget_spec() < u64::MAX ==> b == (sent_sum(self.trace()) == 0),
    {
        self.sent == 0
    }

    /// How many more bytes may be sent now.
    pub fn budget(&self) -> (b: u64)
        requires
            self.wf(),
        ensures
            b == self.budget_spec(),
            !validated_in(self.trace()) ==> sent_sum(self.trace()) + b <= 3 * recv_sum(
                self.trace(),
            ),
    {
        if self.validated {
            u64::MAX
        } else {
            let room = u64::MAX - self.sent;
            proof {
                let t = self.trace@;
                assert(t.take(t.len() as int) =~= t);
            }
            let room = u64::MAX - self.sent;
            let three = 3 * (self.recv as u128) - (self.sent as u128);
            if three < room as u128 {
                three as u64
            } else {
                room
            }
        }
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-8.1
    //# Prior to validating the client address, servers MUST NOT send more
    //# than three times as many bytes as the number of bytes they have
    //# received.
    /// `n` bytes were sent, within `budget()`.
    pub fn on_sent(&mut self, n: u64)
        requires
            old(self).wf(),
            n <= old(self).budget_spec(),
        ensures
            final(self).wf(),
            final(self).trace() == old(self).trace().push(AmpEv::Sent(n as nat)),
            amp_ok(final(self).trace()),
            final(self).budget_spec() <= old(self).budget_spec(),
    {
        let ghost t = self.trace@;
        proof {
            assert(t.take(t.len() as int) =~= t);
        }
        if !self.validated {
            self.sent = self.sent + n;
        }
        self.trace = Ghost(t.push(AmpEv::Sent(n as nat)));
        proof {
            let u = t.push(AmpEv::Sent(n as nat));
            assert(u.drop_last() =~= t);
            lemma_amp_push(t, AmpEv::Sent(n as nat));
        }
    }

    /// The client's address is validated (§8.1: a Handshake packet was processed).
    pub fn validate(&mut self)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).trace() == old(self).trace().push(AmpEv::Validated),
            amp_ok(final(self).trace()),
    {
        let ghost t = self.trace@;
        self.validated = true;
        self.trace = Ghost(t.push(AmpEv::Validated));
        proof {
            let u = t.push(AmpEv::Validated);
            assert(u.drop_last() =~= t);
            lemma_amp_push(t, AmpEv::Validated);
        }
    }

    /// A PATH_RESPONSE with `data` validated the address (§8.2.3).
    pub fn answered(&mut self, Ghost(data): Ghost<[u8; 8]>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).trace() == old(self).trace().push(AmpEv::Answered(data)),
            amp_ok(final(self).trace()),
    {
        let ghost t = self.trace@;
        self.validated = true;
        self.trace = Ghost(t.push(AmpEv::Answered(data)));
        proof {
            let u = t.push(AmpEv::Answered(data));
            assert(u.drop_last() =~= t);
            lemma_amp_push(t, AmpEv::Answered(data));
        }
    }

    /// An event of the path that moves no byte count and validates nothing.
    pub fn note(&mut self, Ghost(e): Ghost<AmpEv>)
        requires
            old(self).wf(),
            !(e is Recv) && !(e is Sent) && !(e is Validated) && !(e is Answered),
        ensures
            final(self).wf(),
            final(self).trace() == old(self).trace().push(e),
            final(self).budget_spec() == old(self).budget_spec(),
            validated_in(final(self).trace()) == validated_in(old(self).trace()),
            amp_ok(final(self).trace()),
    {
        let ghost t = self.trace@;
        self.trace = Ghost(t.push(e));
        proof {
            assert(t.take(t.len() as int) =~= t);
            assert(t.push(e).drop_last() =~= t);
            lemma_amp_push(t, e);
        }
    }

    pub fn is_validated(&self) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == validated_in(self.trace()),
    {
        self.validated
    }
}

} // verus!
