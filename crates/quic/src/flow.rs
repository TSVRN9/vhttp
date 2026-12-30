//! QUIC credit counters (RFC 9000 §4): the receiver's advertised limit with its pending
//! update, and the sender's peer-granted limit. One rule drives MAX_DATA, MAX_STREAM_DATA
//! and MAX_STREAMS.
use vstd::prelude::*;
// Used only in ghost code, which a plain `cargo build` erases.
#[allow(unused_imports)]
use wire::varint::*;

verus! {

// Half-window threshold, fixed window (no autotuning, §4.2).
/// An update is due once less than half the window remains unconsumed, and at once where the client has no credit left
/// (`spent`): it can send nothing more, and `master::owes_data` and `owes_stream_data` owe the update from then on.
pub open spec fn credit_due(limit: u64, consumed: u64, window: u64, spent: bool) -> bool {
    2 * (limit - consumed) < window || spent
}

/// The limit to advertise: a full window past what was consumed, capped.
pub open spec fn credit_target(consumed: u64, window: u64, cap: u64) -> u64 {
    if consumed + window < cap {
        (consumed + window) as u64
    } else {
        cap
    }
}

/// The pending update after `consumed` was reached: a new target if one is due and larger
/// than the limit as sent, else the previous pending value.
pub open spec fn credit_after(limit: u64, consumed: u64, window: u64, cap: u64, prev: Option<u64>, spent: bool) -> Option<
    u64,
> {
    if credit_due(limit, consumed, window, spent) && credit_target(consumed, window, cap) > limit {
        Some(credit_target(consumed, window, cap))
    } else {
        prev
    }
}

/// The value to send again after a loss: `max(prev.unwrap_or(0), limit)`.
pub open spec fn credit_resend(prev: Option<u64>, limit: u64) -> u64 {
    match prev {
        Some(v) => if v > limit {
            v
        } else {
            limit
        },
        None => limit,
    }
}

/// The receiver side of a credit: `limit` is the value as sent, `next` an update not yet sent.
pub struct RecvCredit {
    limit: u64,
    consumed: u64,
    window: u64,
    cap: u64,
    next: Option<u64>,
}

impl RecvCredit {
    pub closed spec fn wf(&self) -> bool {
        &&& self.consumed <= self.limit <= self.cap <= VARINT_MAX
        &&& self.window <= self.cap
        &&& self.limit <= self.consumed + self.window
        &&& self.next matches Some(v) ==> self.limit <= v <= self.cap && v <= self.consumed
            + self.window
        &&& self.undue()
    }

    /// By the half window alone, no larger limit is due than the one pending, or, with none pending, the one sent.
    closed spec fn undue(&self) -> bool {
        let v = match self.next {
            Some(v) => v,
            None => self.limit,
        };
        !(credit_due(v, self.consumed, self.window, false) && credit_target(self.consumed, self.window, self.cap) > v)
    }

    pub closed spec fn limit_spec(&self) -> u64 {
        self.limit
    }

    pub closed spec fn consumed_spec(&self) -> u64 {
        self.consumed
    }

    pub closed spec fn pending_spec(&self) -> Option<u64> {
        self.next
    }

    pub closed spec fn window_spec(&self) -> u64 {
        self.window
    }

    /// The limit we raised, while no update of it is pending: the client was told it.
    pub open spec fn claim(&self) -> Option<u64> {
        if self.pending_spec() is None && self.limit_spec() > self.window_spec() {
            Some(self.limit_spec())
        } else {
            None
        }
    }

    /// The largest limit the peer has been told or will be: the one pending, else the one sent.
    pub open spec fn advertised(&self) -> u64 {
        match self.pending_spec() {
            Some(v) => v,
            None => self.limit_spec(),
        }
    }

    pub closed spec fn cap_spec(&self) -> u64 {
        self.cap
    }

    /// The invariant, in terms of the accessors.
    pub proof fn lemma_wf(&self)
        requires
            self.wf(),
        ensures
            self.consumed_spec() <= self.limit_spec() <= self.cap_spec() <= VARINT_MAX,
            self.window_spec() <= self.cap_spec(),
            self.limit_spec() <= self.consumed_spec() + self.window_spec(),
            self.pending_spec() matches Some(v) ==> self.limit_spec() <= v <= self.cap_spec() && v
                <= self.consumed_spec() + self.window_spec(),
    {
    }

    /// Consumption by a peer that has `counted` of the credit: none left of it, or a byte taken where none was, leaves
    /// the peer with credit, or it has all there is (`cap`). Nothing taken lowers no limit told.
    pub proof fn lemma_consumed_room(c0: RecvCredit, c1: RecvCredit, n: u64, counted: u64)
        requires
            c0.wf(),
            c1.wf(),
            c1.consumed_spec() == c0.consumed_spec() + n,
            c1.limit_spec() == c0.limit_spec(),
            c1.window_spec() == c0.window_spec(),
            c1.cap_spec() == c0.cap_spec(),
            c1.pending_spec() == credit_after(c0.limit_spec(), c1.consumed_spec(), c0.window_spec(), c0.cap_spec(), c0.pending_spec(), counted >= c0.limit_spec()),
            counted <= c0.limit_spec(),
        ensures
            c1.advertised() >= c0.advertised(),
            n > 0 ==> counted < c1.advertised() || c1.advertised() == c1.cap_spec(),
    {
    }

    /// Nothing pending: half the window or more is left to the peer, or there is no larger limit.
    pub proof fn lemma_undue(&self)
        requires
            self.wf(),
            self.pending_spec() is None,
        ensures
            2 * (self.limit_spec() - self.consumed_spec()) >= self.window_spec() || self.limit_spec() == self.cap_spec(),
    {
    }

    pub fn new(window: u64, cap: u64) -> (r: RecvCredit)
        requires
            window <= cap <= VARINT_MAX,
        ensures
            r.wf(),
            r.limit_spec() == window,
            r.consumed_spec() == 0,
            r.pending_spec() is None,
            r.window_spec() == window,
            r.cap_spec() == cap,
    {
        RecvCredit { limit: window, consumed: 0, window, cap, next: None }
    }

    pub fn limit(&self) -> (r: u64)
        ensures
            r == self.limit_spec(),
    {
        self.limit
    }

    pub fn consumed(&self) -> (r: u64)
        ensures
            r == self.consumed_spec(),
    {
        self.consumed
    }

    pub fn pending(&self) -> (r: Option<u64>)
        ensures
            r == self.pending_spec(),
    {
        self.next
    }

    /// Counts `n` more units consumed; an update depends on consumption, and on whether the peer has any credit left
    /// (`spent`: it used all up to the limit).
    pub fn on_consumed(&mut self, n: u64, spent: bool)
        requires
            old(self).wf(),
            old(self).consumed_spec() + n <= old(self).limit_spec(),
        ensures
            final(self).wf(),
            final(self).consumed_spec() == old(self).consumed_spec() + n,
            final(self).limit_spec() == old(self).limit_spec(),
            final(self).window_spec() == old(self).window_spec(),
            final(self).cap_spec() == old(self).cap_spec(),
            final(self).pending_spec() == credit_after(
                old(self).limit_spec(),
                final(self).consumed_spec(),
                old(self).window_spec(),
                old(self).cap_spec(),
                old(self).pending_spec(),
                spent,
            ),
    {
        self.consumed = self.consumed + n;
        let target = if self.consumed + self.window < self.cap {
            self.consumed + self.window
        } else {
            self.cap
        };
        if (spent || 2 * (self.limit - self.consumed) < self.window) && target > self.limit {
            self.next = Some(target);
        }
    }

    /// The pending update was sent: it becomes the enforced limit.
    pub fn commit(&mut self)
        requires
            old(self).wf(),
            old(self).pending_spec() is Some,
        ensures
            final(self).wf(),
            final(self).limit_spec() == old(self).pending_spec()->0,
            final(self).pending_spec() is None,
            final(self).consumed_spec() == old(self).consumed_spec(),
            final(self).window_spec() == old(self).window_spec(),
            final(self).cap_spec() == old(self).cap_spec(),
    {
        if let Some(v) = self.next {
            self.limit = v;
        }
        self.next = None;
    }

    /// The frame carrying the limit was lost: send the current value again.
    pub fn on_lost(&mut self)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).pending_spec() == Some(credit_resend(old(self).pending_spec(), old(self).limit_spec())),
            final(self).limit_spec() == old(self).limit_spec(),
            final(self).consumed_spec() == old(self).consumed_spec(),
            final(self).window_spec() == old(self).window_spec(),
            final(self).cap_spec() == old(self).cap_spec(),
            final(self).advertised() >= old(self).advertised(),
    {
        let cur = match self.next {
            Some(v) => v,
            None => 0,
        };
        self.next = Some(if cur > self.limit { cur } else { self.limit });
    }
}

/// The sender side of a credit (§4.1): the peer's limit and how much of it was used.
pub struct SendCredit {
    max: u64,
    used: u64,
}

impl SendCredit {
    pub closed spec fn wf(&self) -> bool {
        self.used <= self.max
    }

    pub closed spec fn max_spec(&self) -> u64 {
        self.max
    }

    pub closed spec fn used_spec(&self) -> u64 {
        self.used
    }

    pub closed spec fn available_spec(&self) -> u64 {
        (self.max - self.used) as u64
    }

    /// The invariant, in terms of the accessors.
    pub proof fn lemma_wf(&self)
        requires
            self.wf(),
        ensures
            self.used_spec() <= self.max_spec(),
            self.available_spec() == self.max_spec() - self.used_spec(),
    {
    }

    pub fn new(max: u64) -> (r: SendCredit)
        ensures
            r.wf(),
            r.max_spec() == max,
            r.used_spec() == 0,
    {
        SendCredit { max, used: 0 }
    }

    pub fn max(&self) -> (r: u64)
        ensures
            r == self.max_spec(),
    {
        self.max
    }

    pub fn used(&self) -> (r: u64)
        ensures
            r == self.used_spec(),
    {
        self.used
    }

    pub fn available(&self) -> (r: u64)
        requires
            self.wf(),
        ensures
            r == self.available_spec(),
    {
        self.max - self.used
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-4.1
    //# A sender MUST ignore any MAX_STREAM_DATA or MAX_DATA frames that do
    //# not increase flow control limits.
    //= https://www.rfc-editor.org/rfc/rfc9000#section-13.3
    //# A receiver MUST accept packets containing an outdated frame, such as a
    //# MAX_DATA frame carrying a smaller maximum data value than one found in
    //# an older packet.
    pub fn on_max(&mut self, v: u64)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).max_spec() == if v > old(self).max_spec() {
                v
            } else {
                old(self).max_spec()
            },
            final(self).used_spec() == old(self).used_spec(),
    {
        if v > self.max {
            self.max = v;
        }
    }

    pub fn consume(&mut self, n: u64)
        requires
            old(self).wf(),
            n <= old(self).available_spec(),
        ensures
            final(self).wf(),
            final(self).max_spec() == old(self).max_spec(),
            final(self).used_spec() == old(self).used_spec() + n,
    {
        self.used = self.used + n;
    }
}

} // verus!
