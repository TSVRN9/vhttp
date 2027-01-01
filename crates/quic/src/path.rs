//! The path table (RFC 9000 §8.2, §9): per-path amplification budgets, the PATH_CHALLENGE
//! we send on a path and the PATH_RESPONSEs we owe on it. Sans-IO: the shell supplies the
//! challenge data (randomness) and times; 3d2 builds and sends the frames.
use vstd::prelude::*;

use crate::mem::exact_copy;
use byteq::budget::{tick, Budget};
use byteq::capvec::{CapVec, SlotType};

use crate::smallq::SmallQ;
#[cfg(verus_keep_ghost)]
use crate::api_spec::chals_by::asked_data;
#[cfg(verus_keep_ghost)]  // spec fn: erased in a plain build
use crate::api_spec::p10a::{first_evictable, first_unproved};
#[cfg(verus_keep_ghost)]
use crate::api_spec::path_run::{lemma_ran_new, lemma_ran_same, lemma_ran_step, path_ran, val_of, val_run};
#[cfg(verus_keep_ghost)]
use crate::api_spec::evict::{path_id_max, path_slot, paths_replace, slot_free};
use crate::amp::*;
#[allow(unused_imports)]
use crate::codes::*;
use crate::datagram::PathId;
use crate::lifecycle::*;

verus! {

// `Connection` adds a path only for a packet that passes its gate, so spoofed garbage and replays take
// no slot, but an on-path attacker racing first copies of authentic packets from other addresses still
// can. `evict_for_new` makes room; no connection or shell calls it yet, so a path past the MAX_PATHS-th is
// still dropped (carryover sc-cf-path-evict). An ID is never used twice (`fresh_id`).
pub const MAX_PATHS: usize = 16;

//= https://www.rfc-editor.org/rfc/rfc9000#section-21.9
//# Endpoints MAY respond to this condition with a connection
//# error or by dropping packets.
/// Responses owed per path; further challenges are dropped until responses go out (the peer
/// retransmits, §8.2.1 MAY). 3d2 drops a whole packet whose challenges exceed
/// `response_room`, so a challenge is never lost inside a packet that is acknowledged.
pub const MAX_RESPONSES: usize = 4;

/// The IDs of ours that the table records as heard: the 16 a connection ever issues (`cid::ISSUE_CAP_LIFETIME`) and the one the client chose
/// for its first packets, if it has our length. No other passes `Connection`'s gate. Past that many, a further one is not recorded
/// (`Paths::unrecorded`).
pub const MAX_HEARD: usize = 17;

/// Bit `k` of the path's record: the peer used the `k`th ID recorded on it.
pub open spec fn bit(m: u32, k: u32) -> bool {
    m & (1u32 << k) != 0
}

/// Path `p`'s record against the table's IDs `names`, the first `nn` of them: its bits are those of its history, each recorded ID
/// that it heard has its bit, and an ID of our length that it heard is recorded unless the table is full.
pub open spec fn path_heard(names: Seq<[u8; 8]>, nn: int, p: SpecPath) -> bool {
    &&& forall|k: u32| k < 32 && #[trigger] bit(p.heard, k) ==> k < nn && p.peer_dcids.contains(names[k as int]@)
    &&& forall|k: u32| k < nn && p.peer_dcids.contains(#[trigger] names[k as int]@) ==> bit(p.heard, k)
    &&& forall|x: Seq<u8>| #[trigger] p.peer_dcids.contains(x) && x.len() == 8 ==> nn == MAX_HEARD || exists|k: int|
        0 <= k < nn && #[trigger] names[k]@ == x
}

proof fn lemma_bit_set(m: u32, k: u32, j: u32)
    requires
        k < 32,
        j < 32,
    ensures
        bit(m | (1u32 << k), j) == (bit(m, j) || j == k),
{
    assert(((m | (1u32 << k)) & (1u32 << j) != 0) == (m & (1u32 << j) != 0 || j == k)) by (bit_vector)
        requires
            k < 32,
            j < 32,
    ;
}

proof fn lemma_bit_zero(j: u32)
    ensures
        !bit(0, j),
{
    assert(0u32 & (1u32 << j) == 0) by (bit_vector);
}

proof fn lemma_bits_meet(a: u32, b: u32) -> (k: u32)
    requires
        a & b != 0,
    ensures
        k < 32,
        bit(a, k),
        bit(b, k),
{
    assert((forall|j: u32| j < 32 ==> !(#[trigger] (a & (1u32 << j)) != 0 && b & (1u32 << j) != 0)) ==> a & b == 0) by (bit_vector);
    choose|k: u32| k < 32 && a & (#[trigger] (1u32 << k)) != 0 && b & (1u32 << k) != 0
}

proof fn lemma_bits_apart(a: u32, b: u32, k: u32)
    requires
        a & b == 0,
        k < 32,
    ensures
        !(bit(a, k) && bit(b, k)),
{
    assert(!(a & (1u32 << k) != 0 && b & (1u32 << k) != 0)) by (bit_vector)
        requires
            a & b == 0,
            k < 32,
    ;
}

/// The answer to a sent challenge is taken until this many later ones went out (RFC 9000 §8.2.3;
/// `master::answer_counts`): the one out and `MAX_PAST` kept, or, with none out sent, one more kept (`PAST_CAP`).
pub const MAX_PAST: usize = 8;

/// The room for kept challenges.
pub const PAST_CAP: usize = 9;

/// `s` with the challenge `e` (data, sent in 1200 bytes) kept: the oldest is forgotten when `PAST_CAP` are.
pub open spec fn past_push(s: Seq<([u8; 8], bool)>, e: ([u8; 8], bool)) -> Seq<([u8; 8], bool)> {
    if s.len() < PAST_CAP {
        s.push(e)
    } else {
        s.drop_first().push(e)
    }
}

/// What stays kept once a later challenge went out.
pub open spec fn past_trim(s: Seq<([u8; 8], bool)>) -> Seq<([u8; 8], bool)> {
    if s.len() > MAX_PAST {
        s.drop_first()
    } else {
        s
    }
}

/// A kept challenge has the data `d`.
pub open spec fn past_has(s: Seq<([u8; 8], bool)>, d: [u8; 8]) -> bool {
    s.contains((d, true)) || s.contains((d, false))
}

/// A kept challenge with the data `d` went in a datagram of 1200 bytes.
pub open spec fn past_wide(s: Seq<([u8; 8], bool)>, d: [u8; 8]) -> bool {
    s.contains((d, true))
}

/// `Paths`'s count of the kept challenges older than a lost probe (`SpecPath::lost`) once one more is kept: a full `past`
/// drops its oldest.
pub open spec fn lost_push(s: Seq<([u8; 8], bool)>, lost: u8) -> u8 {
    if s.len() >= PAST_CAP && lost > 0 {
        (lost - 1) as u8
    } else {
        lost
    }
}

/// ... and once a later one went out (`past_trim`).
pub open spec fn lost_trim(s: Seq<([u8; 8], bool)>, lost: u8) -> u8 {
    if s.len() > MAX_PAST && lost > 0 {
        (lost - 1) as u8
    } else {
        lost
    }
}

/// The newest kept challenge with the data `x` is one of the oldest `lost`.
pub open spec fn past_older(s: Seq<([u8; 8], bool)>, x: [u8; 8], lost: u8) -> bool {
    lost <= s.len() && past_has(s.take(lost as int), x) && !past_has(s.skip(lost as int), x)
}

/// The kept challenges, inline: a path's slot holds them (`PATH_BYTES`), nothing is allocated.
#[derive(Clone, Copy)]
pub struct Past {
    e: [([u8; 8], bool); PAST_CAP],
    n: u8,
}

impl Past {
    pub closed spec fn view(&self) -> Seq<([u8; 8], bool)> {
        if self.n <= PAST_CAP {
            self.e@.take(self.n as int)
        } else {
            Seq::empty()
        }
    }

    pub closed spec fn wf(&self) -> bool {
        self.n <= PAST_CAP
    }

    fn new() -> (r: Past)
        ensures
            r.wf(),
            r.view() == Seq::<([u8; 8], bool)>::empty(),
    {
        let r = Past { e: [([0u8;8], false); PAST_CAP], n: 0 };
        proof {
            assert(r.view() =~= Seq::<([u8; 8], bool)>::empty());
        }
        r
    }

    /// The next one kept drops the oldest.
    fn full(&self) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == (self.view().len() >= PAST_CAP),
    {
        self.n as usize >= PAST_CAP
    }

    /// `trim` drops the oldest.
    fn over(&self) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == (self.view().len() > MAX_PAST),
    {
        self.n as usize > MAX_PAST
    }

    /// How many are older than the newest.
    fn older_count(&self) -> (r: u8)
        requires
            self.wf(),
            self.view().len() > 0,
        ensures
            r == self.view().len() - 1,
    {
        self.n - 1
    }

    fn push(&mut self, x: ([u8; 8], bool))
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).view() == past_push(old(self).view(), x),
    {
        if (self.n as usize) < PAST_CAP {
            let n = self.n as usize;
            self.e[n] = x;
            self.n = n as u8 + 1;
            proof {
                assert(self.view() =~= past_push(old(self).view(), x));
            }
            return;
        }
        let mut i: usize = 0;
        while i + 1 < PAST_CAP
            invariant
                self.n == PAST_CAP,
                i < PAST_CAP,
                forall|k: int| 0 <= k < i ==> #[trigger] self.e@[k] == old(self).e@[k + 1],
                forall|k: int| i <= k < PAST_CAP ==> #[trigger] self.e@[k] == old(self).e@[k],
            decreases PAST_CAP - i,
        {
            let y = self.e[i + 1];
            self.e[i] = y;
            i += 1;
        }
        self.e[PAST_CAP - 1] = x;
        proof {
            assert(self.view() =~= past_push(old(self).view(), x));
        }
    }

    /// Forget the oldest when more than `MAX_PAST` are kept: a later challenge went out.
    fn trim(&mut self)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).view() == past_trim(old(self).view()),
    {
        if self.n as usize <= MAX_PAST {
            return;
        }
        let mut i: usize = 0;
        while i + 1 < PAST_CAP
            invariant
                self.n == PAST_CAP,
                i < PAST_CAP,
                forall|k: int| 0 <= k < i ==> #[trigger] self.e@[k] == old(self).e@[k + 1],
                forall|k: int| i <= k < PAST_CAP ==> #[trigger] self.e@[k] == old(self).e@[k],
            decreases PAST_CAP - i,
        {
            let y = self.e[i + 1];
            self.e[i] = y;
            i += 1;
        }
        self.n = MAX_PAST as u8;
        proof {
            assert(self.view() =~= past_trim(old(self).view()));
        }
    }

    /// `past_older`.
    fn older(&self, x: [u8; 8], lost: u8) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == past_older(self.view(), x, lost),
    {
        let ghost s = self.view();
        proof {
            assert(s =~= self.e@.take(self.n as int));
        }
        if lost > self.n {
            return false;
        }
        let mut i: usize = self.n as usize;
        while i > 0
            invariant
                self.n <= PAST_CAP,
                lost <= self.n,
                s == self.e@.take(self.n as int),
                s == self.view(),
                i <= self.n,
                forall|k: int| i <= k < s.len() ==> (#[trigger] s[k]).0 != x,
            decreases i,
        {
            let (y, w) = self.e[i - 1];
            if y == x {
                proof {
                    assert(y =~= x);
                    assert(s[i - 1] == (x, w));
                    if i - 1 < lost {
                        assert(s.take(lost as int)[i - 1] == (x, w));
                        assert(s.take(lost as int).contains((x, w)));
                        assert forall|b: bool| !#[trigger] s.skip(lost as int).contains((x, b)) by {
                            if s.skip(lost as int).contains((x, b)) {
                                let k = choose|k: int| 0 <= k < s.skip(lost as int).len() && s.skip(lost as int)[k] == (x, b);
                                assert(s[lost + k].0 == x);
                            }
                        }
                    } else {
                        assert(s.skip(lost as int)[i - 1 - lost] == (x, w));
                        assert(s.skip(lost as int).contains((x, w)));
                    }
                }
                return i - 1 < lost as usize;
            }
            proof {
                assert(s[i - 1].0 != x);
            }
            i -= 1;
        }
        proof {
            assert forall|b: bool| !#[trigger] s.take(lost as int).contains((x, b)) by {
                if s.take(lost as int).contains((x, b)) {
                    let k = choose|k: int| 0 <= k < s.take(lost as int).len() && s.take(lost as int)[k] == (x, b);
                    assert(s[k].0 == x);
                }
            }
        }
        false
    }

    /// Whether a kept challenge has the data `d`, and if one of them went in 1200 bytes.
    fn find(&self, d: [u8; 8]) -> (r: Option<bool>)
        requires
            self.wf(),
        ensures
            r is Some <==> past_has(self.view(), d),
            r matches Some(w) ==> w == past_wide(self.view(), d),
    {
        let mut i: usize = 0;
        let mut found: Option<bool> = None;
        while i < self.n as usize
            invariant
                self.n <= PAST_CAP,
                i <= self.n,
                found is None ==> forall|k: int| 0 <= k < i ==> (#[trigger] self.e@[k]).0 != d,
                found matches Some(w) ==> exists|k: int| 0 <= k < i && #[trigger] self.e@[k] == (d, w),
                found != Some(true) ==> forall|k: int| 0 <= k < i ==> #[trigger] self.e@[k] != (d, true),
            decreases self.n - i,
        {
            let (x, w) = self.e[i];
            if x == d {
                proof {
                    assert(x =~= d);
                    assert(self.e@[i as int] == (d, w));
                }
                if w || found.is_none() {
                    found = Some(w);
                }
            } else {
                assert(self.e@[i as int].0 != d);
            }
            i += 1;
        }
        proof {
            let s = self.view();
            assert(s =~= self.e@.take(self.n as int));
            assert forall|b: bool| #[trigger] s.contains((d, b)) implies found is Some && (b ==> found == Some(true)) by {
                let k = choose|k: int| 0 <= k < s.len() && s[k] == (d, b);
                assert(self.e@[k] == (d, b));
            }
            if let Some(w) = found {
                let k = choose|k: int| 0 <= k < self.n && #[trigger] self.e@[k] == (d, w);
                assert(s[k] == (d, w));
                assert(s.contains((d, w)));
                if !w && s.contains((d, true)) {
                    let j = choose|j: int| 0 <= j < s.len() && s[j] == (d, true);
                    assert(self.e@[j] == (d, true));
                }
            }
        }
        found
    }
}

#[derive(Clone, Copy)]
#[cfg_attr(feature = "test-support", derive(Debug, PartialEq, Eq))]
pub enum PathState {
    Unvalidated,
    Validating,
    Validated,
}

/// One network path.
pub struct Path {
    id: PathId,
    amp: AmpBudget,
    state: PathState,
    /// Our outstanding PATH_CHALLENGE: data, the time `start_challenge` ran, and whether the
    /// datagram carrying it reached 1200 bytes.
    challenge: Option<([u8; 8], u64, bool)>,
    /// Started but not yet sent.
    challenge_owed: bool,
    /// A challenge in a datagram of at least 1200 bytes was answered.
    mtu_ok: bool,
    /// A challenge expired on a Validated path whose MTU is not confirmed. That is any such
    /// challenge, including §9.3.3's old-path challenge in 3d2's `migrate`, not only an MTU
    /// probe: the path cannot be shown to carry 1200-byte datagrams (§14.2), so only probes
    /// and CONNECTION_CLOSE may be sent on it.
    mtu_failed: bool,
    /// PATH_RESPONSE data owed, oldest first.
    responses: SmallQ<[u8; 8]>,
    /// The peer CID we send with on this path; None: nothing may be sent there (§9.5).
    dcid: Option<Vec<u8>>,
    /// Our CID the peer last used on this path.
    peer_used: Option<Vec<u8>>,
    challenges_rcvd: Ghost<Seq<[u8; 8]>>,
    responses_taken: Ghost<Seq<[u8; 8]>>,
    dcids: Ghost<Seq<Seq<u8>>>,
    peer_dcids: Ghost<Seq<Seq<u8>>>,
    chals: Ghost<Seq<(int, Seq<u8>)>>,
    /// Challenges sent and no longer waited for (RFC 9000 §8.2.3: an answer to any validates).
    past: Past,
    /// How many of the oldest `past` are older than the last challenge sent in 1200 bytes and given up while the path was
    /// not confirmed to carry them: an answer to one of those, however late, does not undo that
    /// (docs/rca/2026-12-31-a-late-answer-past-a-lost-probe.md). Zero once a later one is answered.
    lost: u8,
    /// The IDs of ours the peer used on the path, as bits over `Paths::names`.
    heard: u32,
    /// The data of the newest `PAST_CAP` challenges sent, answered or not, each with whether its datagram reached 1200
    /// bytes (`sent_ok`): data another path sent too validates neither (§8.2.1).
    sent: Past,
    /// `dcid` was given fresh, to this path alone since (`Connection::unlone`), and no datagram went on the path since (`on_sent`).
    lone: bool,
}

impl Path {
    /// The outstanding challenge is kept in `past` and cleared (split from `Paths::abandon_at` for the rlimit).
    #[verifier::spinoff_prover]
    fn give_up_challenge(&mut self)
        requires
            old(self).past.wf(),
            old(self).challenge is Some,
        ensures
            final(self).past.wf(),
            final(self).past.view() == past_push(old(self).past.view(), (old(self).challenge.unwrap().0, old(self).challenge.unwrap().2)),
            final(self).lost == lost_after(old(self)@),
            *final(self) == (Path { challenge: None, past: final(self).past, lost: final(self).lost, ..*old(self) }),
    {
        if let Some((d, _, padded)) = self.challenge {
            let full = self.past.full();
            self.past.push((d, padded));
            if padded && !self.mtu_ok {
                self.lost = self.past.older_count();
            } else if full && self.lost > 0 {
                self.lost = self.lost - 1;
            }
        }
        self.challenge = None;
    }

    /// What dropping it visits and frees, a term per buffer (no `..`: a new field fails to compile until it has one).
    closed spec fn drop_work(&self) -> nat {
        let Path {
            id: _,
            amp,
            state: _,
            challenge: _,
            challenge_owed: _,
            mtu_ok: _,
            mtu_failed: _,
            responses,
            dcid: _dcid,
            peer_used: _peer_used,
            challenges_rcvd: _,
            responses_taken: _,
            dcids: _,
            peer_dcids: _,
            chals: _,
            past: _,
            lost: _,
            heard: _,
            sent: _,
            lone: _,
        } = *self;
        amp.drop_work()
        // `responses`: `Copy` elements.
        + responses.drop_work()
        // `dcid`
        + 1
        // `peer_used`
        + 1
    }

    proof fn lemma_drop_work(&self)
        ensures
            self.drop_work() == self.responses.cap_spec() + 3,
    {
        self.amp.lemma_drop_work();
        self.responses.lemma_drop_work();
    }
}

pub struct SpecPath {
    pub id: PathId,
    pub state: PathState,
    pub amp_trace: Seq<AmpEv>,
    pub budget: u64,
    pub challenge: Option<([u8; 8], u64, bool)>,
    pub owed: bool,
    pub mtu_ok: bool,
    pub mtu_failed: bool,
    pub responses: Seq<[u8; 8]>,
    pub dcid: Option<Seq<u8>>,
    pub peer_used: Option<Seq<u8>>,
    /// Every PATH_CHALLENGE data received on the path, in order.
    pub challenges_rcvd: Seq<[u8; 8]>,
    /// Every PATH_RESPONSE data handed out by `take_response`, in order.
    pub responses_taken: Seq<[u8; 8]>,
    /// Every peer CID the path was given to send with while the connection was not Closed, in order (§9.5).
    pub dcids: Seq<Seq<u8>>,
    /// Every CID of ours the peer used on the path, in order (`peer_used` is the last).
    pub peer_dcids: Seq<Seq<u8>>,
    /// The data of every PATH_CHALLENGE started on the path, in order, each with the slice (0 to 3) of its call's random
    /// input that it is.
    pub chals: Seq<(int, Seq<u8>)>,
    /// The sent challenges given up or replaced that are still answered for, oldest first, each with whether its datagram
    /// reached 1200 bytes.
    pub past: Seq<([u8; 8], bool)>,
    /// `peer_dcids` as bits over the table's recorded IDs (`path_heard`).
    pub heard: u32,
    /// The newest `PAST_CAP` challenges sent, answered or not, oldest first (`past`'s shape).
    pub sent: Seq<([u8; 8], bool)>,
    /// How many of the oldest `past` are older than a challenge of 1200 bytes given up while `mtu_ok` was not set.
    pub lost: u8,
    /// No other path was ever given its DCID, and no datagram went on it since: RFC 9000 §9.5 binds such an ID to no address.
    pub lone: bool,
}

pub open spec fn opt_view(o: Option<Vec<u8>>) -> Option<Seq<u8>> {
    match o {
        Some(v) => Some(v@),
        None => None,
    }
}

pub open spec fn opt_slice_view(o: Option<&[u8]>) -> Option<Seq<u8>> {
    match o {
        Some(v) => Some(v@),
        None => None,
    }
}

impl View for Path {
    type V = SpecPath;

    closed spec fn view(&self) -> SpecPath {
        SpecPath {
            id: self.id,
            state: self.state,
            amp_trace: self.amp.trace(),
            budget: self.amp.budget_spec(),
            challenge: self.challenge,
            owed: self.challenge_owed,
            mtu_ok: self.mtu_ok,
            mtu_failed: self.mtu_failed,
            responses: self.responses@,
            dcid: opt_view(self.dcid),
            peer_used: opt_view(self.peer_used),
            challenges_rcvd: self.challenges_rcvd@,
            responses_taken: self.responses_taken@,
            dcids: self.dcids@,
            peer_dcids: self.peer_dcids@,
            chals: self.chals@,
            past: self.past.view(),
            heard: self.heard,
            sent: self.sent.view(),
            lost: self.lost,
            lone: self.lone,
        }
    }
}

/// `a` is `b` with some elements left out, in order: `f` maps each element of `a` to its
/// position in `b`, strictly increasing.
pub open spec fn subseq_at<A>(a: Seq<A>, b: Seq<A>, f: Seq<int>) -> bool {
    &&& f.len() == a.len()
    &&& forall|k: int| 0 <= k < f.len() ==> 0 <= #[trigger] f[k] < b.len() && b[f[k]] == a[k]
    &&& forall|j: int, k: int| 0 <= j < k < f.len() ==> #[trigger] f[j] < #[trigger] f[k]
}

pub open spec fn is_subseq<A>(a: Seq<A>, b: Seq<A>) -> bool {
    exists|f: Seq<int>| #[trigger] subseq_at(a, b, f)
}

proof fn lemma_subseq_push_both<A>(a: Seq<A>, b: Seq<A>, x: A)
    requires
        is_subseq(a, b),
    ensures
        is_subseq(a.push(x), b.push(x)),
{
    let f = choose|f: Seq<int>| subseq_at(a, b, f);
    let g = f.push(b.len() as int);
    assert(subseq_at(a.push(x), b.push(x), g));
}

proof fn lemma_subseq_push_right<A>(a: Seq<A>, b: Seq<A>, x: A)
    requires
        is_subseq(a, b),
    ensures
        is_subseq(a, b.push(x)),
{
    let f = choose|f: Seq<int>| subseq_at(a, b, f);
    assert(subseq_at(a, b.push(x), f));
}

proof fn lemma_subseq_prefix<A>(a: Seq<A>, c: Seq<A>, b: Seq<A>)
    requires
        is_subseq(a + c, b),
    ensures
        is_subseq(a, b),
{
    let f = choose|f: Seq<int>| subseq_at(a + c, b, f);
    let g = f.take(a.len() as int);
    assert forall|k: int| 0 <= k < g.len() implies 0 <= #[trigger] g[k] < b.len() && b[g[k]]
        == a[k] by {
        assert(f[k] == g[k]);
        assert((a + c)[k] == a[k]);
    }
    assert forall|j: int, k: int| 0 <= j < k < g.len() implies #[trigger] g[j] < #[trigger] g[k] by {
        assert(f[j] < f[k]);
    }
    assert(subseq_at(a, b, g));
}

/// The path's state after a fresh `insert`.
pub open spec fn fresh_path(id: PathId) -> SpecPath {
    SpecPath {
        id,
        state: PathState::Unvalidated,
        amp_trace: Seq::empty(),
        budget: 0,
        challenge: None,
        owed: false,
        mtu_ok: false,
        mtu_failed: false,
        responses: Seq::empty(),
        dcid: None,
        peer_used: None,
        challenges_rcvd: Seq::empty(),
        responses_taken: Seq::empty(),
        dcids: Seq::empty(),
        peer_dcids: Seq::empty(),
        chals: Seq::empty(),
        past: Seq::empty(),
        heard: 0,
        sent: Seq::empty(),
        lost: 0,
        lone: false,
    }
}

/// `p` with its DCID set to `d`, and `d` added to its history if `rec`.
pub open spec fn dcid_set(p: SpecPath, d: Option<Seq<u8>>, rec: bool) -> SpecPath {
    SpecPath {
        dcid: d,
        dcids: match d {
            Some(c) if rec => p.dcids.push(c),
            _ => p.dcids,
        },
        lone: false,
        ..p
    }
}

/// `p` with no DCID, and `c` left out of its history.
pub open spec fn forgot_path(p: SpecPath, drop: bool) -> SpecPath {
    SpecPath {
        dcid: None,
        dcids: if drop {
            p.dcids.drop_last()
        } else {
            p.dcids
        },
        lone: false,
        ..p
    }
}

/// A sent challenge, waiting for its response or its timeout.
pub open spec fn timed(p: SpecPath) -> bool {
    p.challenge is Some && !p.owed
}

/// When a sent challenge is abandoned: `3·pto_us` after it started (§8.2.4), saturating.
pub open spec fn expiry(p: SpecPath) -> u64 {
    p.challenge.unwrap().1
}

pub open spec fn expired(p: SpecPath, now: u64) -> bool {
    timed(p) && now >= expiry(p)
}

/// A path we may send ordinary data on: validated, and no MTU probe failed.
pub open spec fn usable(p: SpecPath) -> bool {
    p.state is Validated && !p.mtu_failed
}

/// A path that has proved all a validation asks (RFC 9000 §8.2, §8.2.1): its address, and that it carries 1200 bytes. It stays so.
pub open spec fn proven(p: SpecPath) -> bool {
    p.state is Validated && p.mtu_ok
}

/// An expiring challenge on this path was an MTU probe.
pub open spec fn mtu_fail(p: SpecPath) -> bool {
    p.state is Validated && !p.mtu_ok
}

/// `data` answers the path's sent challenge.
pub open spec fn answers(p: SpecPath, data: [u8; 8]) -> bool {
    p.challenge matches Some((d, _, _)) && d == data && !p.owed
}

/// `data` was sent in a challenge of the path's that it still answers for: the one out, or a kept one.
pub open spec fn takes(p: SpecPath, data: [u8; 8]) -> bool {
    answers(p, data) || past_has(p.past, data)
}

/// `data` is of one of the newest `PAST_CAP` challenges sent on the path, answered or not: what an answer may count for
/// (`master::answer_counts`, RFC 9000 §8.2.4).
pub open spec fn recent(p: SpecPath, data: [u8; 8]) -> bool {
    past_has(p.sent, data)
}

/// A path other than `q` sent `data` among its newest.
pub open spec fn sent_elsewhere(o: Paths, q: PathId, data: [u8; 8]) -> bool {
    exists|r: PathId| r != q && #[trigger] o.has(r) && recent(o.path(r), data)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.1
//# The endpoint MUST use unpredictable data in every PATH_CHALLENGE
//# frame so that it can associate the peer's response with the
//# corresponding PATH_CHALLENGE.
/// An answer `data` can be associated with a challenge of `q`'s: `q` takes it, sent it among its newest (a kept one that
/// is older is of a validation abandoned long since, §8.2.4; docs/rca/2026-12-30-a-kept-challenge-older-than-the-newest.md),
/// and no other path did.
pub open spec fn sole_taker(o: Paths, q: PathId, data: [u8; 8]) -> bool {
    &&& takes(o.path(q), data)
    &&& recent(o.path(q), data)
    &&& !sent_elsewhere(o, q, data)
}

/// No two paths are the sole taker of the same data.
pub proof fn lemma_sole_one(o: Paths, p: PathId, q: PathId, data: [u8; 8])
    requires
        o.has(p),
        o.has(q),
        sole_taker(o, p, data),
        sole_taker(o, q, data),
    ensures
        p == q,
{
    if p != q {
        assert(sent_elsewhere(o, q, data));
    }
}

/// `data` answers, on a path not validated, a kept challenge older than the one of 1200 bytes that was given up (`lost`).
/// (A validated one either has no such probe or is marked already.)
pub open spec fn shadowed(p: SpecPath, data: [u8; 8]) -> bool {
    !(p.state is Validated) && !answers(p, data) && past_older(p.past, data, p.lost)
}

/// `lost` after the path's challenge is given up: all that was kept is older than a probe.
pub open spec fn lost_after(p: SpecPath) -> u8 {
    if p.challenge.unwrap().2 && !p.mtu_ok {
        (past_push(p.past, (p.challenge.unwrap().0, true)).len() - 1) as u8
    } else {
        lost_push(p.past, p.lost)
    }
}

/// The path once `data`, which it `takes`, came back (`budget` aside). A kept challenge's answer does what one in time does,
/// but that an answer to one older than a probe of 1200 bytes since given up leaves the path marked (`mtu_failed`), as it
/// would have been had the answer come first;
/// the challenge out stays, except one sent in less than 1200 bytes on a path whose MTU is then unconfirmed: it is kept
/// too, so that a padded probe can go (§8.2.3) and the small one's end says nothing of the MTU.
pub open spec fn answered_path(p: SpecPath, data: [u8; 8]) -> SpecPath {
    let cur = answers(p, data);
    let wide = p.mtu_ok || (cur && p.challenge.unwrap().2) || past_wide(p.past, data);
    let retire = !cur && !wide && !p.owed && (p.challenge matches Some(c) && !c.2);
    SpecPath {
        state: PathState::Validated,
        amp_trace: p.amp_trace.push(AmpEv::Answered(data)),
        challenge: if cur || retire { None } else { p.challenge },
        mtu_ok: wide,
        mtu_failed: !cur && !wide && (p.mtu_failed || shadowed(p, data)),
        lost: if !shadowed(p, data) { 0 } else if retire { lost_push(p.past, p.lost) } else { p.lost },
        past: if retire { past_push(p.past, (p.challenge.unwrap().0, false)) } else { p.past },
        ..p
    }
}

/// The history once `id`, failed after or not, had an answer: each validation makes it the last validated, a first one or
/// once more (§8.2.3; `master::last_valid`, docs/rca/2026-12-28-reverts-to-the-path-left.md). A failed one stays out.
pub open spec fn hist_after(h: Seq<PathId>, id: PathId, failed: bool) -> Seq<PathId> {
    if failed {
        h
    } else {
        hist_note(h, id)
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-19.17
//# The recipient of this frame MUST generate a PATH_RESPONSE frame
//# (Section 19.18) containing the same Data value.
/// A PATH_CHALLENGE with data `y` taken on the path `o`: recorded once, and its response owed on that path with the same
/// data, unless `MAX_RESPONSES` are owed already (then the peer retransmits).
pub open spec fn challenge_taken(o: SpecPath, c: SpecPath, y: Seq<u8>) -> bool {
    exists|a: [u8; 8]| a@ == y && c == (SpecPath {
        responses: if o.responses.len() < MAX_RESPONSES { o.responses.push(a) } else { o.responses },
        challenges_rcvd: #[trigger] o.challenges_rcvd.push(a),
        amp_trace: o.amp_trace.push(AmpEv::Challenged(a)),
        ..o
    })
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.2
//# This requirement MUST NOT be enforced by the endpoint that initiates
//# path validation, as that would enable an attack on migration; see
//# Section 9.3.3.
/// A PATH_RESPONSE with data `y` taken, on whatever path it came: a path becomes validated only if it is the sole
/// taker of that data (`sole_taker`), and the sole taker is validated.
pub open spec fn response_taken(o: Paths, c: Paths, y: Seq<u8>) -> bool {
    exists|a: [u8; 8]| a@ == y && #[trigger] response_data(o, c, a)
}

pub open spec fn response_data(o: Paths, c: Paths, a: [u8; 8]) -> bool {
    &&& forall|q: PathId| #[trigger] o.has(q) && !(o.state_spec(q) is Validated) && c.state_spec(q) is Validated ==> sole_taker(o, q, a)
    &&& forall|q: PathId| #[trigger] o.has(q) && sole_taker(o, q, a) ==> c.state_spec(q) is Validated
    // a challenge with that data is out no more, but where another path had sent it too and it was nobody's
    &&& forall|q: PathId| #[trigger] c.has(q) && answers(c.path(q), a) ==> sent_elsewhere(o, q, a)
}

pub open spec fn path_ok(p: SpecPath) -> bool {
    &&& amp_ok(p.amp_trace)
    // Its state is what its history says, and its history is allowed (RFC 9000 §8, §9).
    &&& path_ran(p)
    &&& p.responses.len() <= MAX_RESPONSES
    &&& is_subseq(p.responses_taken + p.responses, p.challenges_rcvd)
    &&& (p.state is Validated) == validated_in(p.amp_trace)
    &&& p.owed ==> p.challenge is Some
    &&& p.challenge matches Some((d, _, _)) ==> p.chals.len() > 0 && p.chals.last().1 == d@
    &&& p.state is Unvalidated ==> p.challenge is None
    &&& p.state is Validating ==> p.challenge is Some
    &&& p.dcid matches Some(c) ==> c.len() <= MAX_CID_LEN
    &&& p.peer_used matches Some(c) ==> c.len() <= MAX_CID_LEN && p.peer_dcids.contains(c)
    // what was sent among the newest is its history's
    &&& sent_told(p)
}

/// `sent` is the newest of what the history sent. (Opaque: what has `path_ok` of a table need not look in.)
#[verifier::opaque]
pub open spec fn sent_told(p: SpecPath) -> bool {
    ring_data(p.sent) == newest(asked_data(p.amp_trace))
}

/// The newest `PAST_CAP` of `s`.
pub open spec fn newest(s: Seq<Seq<u8>>) -> Seq<Seq<u8>> {
    if s.len() <= PAST_CAP {
        s
    } else {
        s.skip(s.len() - PAST_CAP)
    }
}

/// The data of a ring's entries.
pub open spec fn ring_data(s: Seq<([u8; 8], bool)>) -> Seq<Seq<u8>> {
    s.map_values(|e: ([u8; 8], bool)| e.0@)
}

/// The history `t` has an answer to a challenge of ours.
pub open spec fn trace_answered(t: Seq<AmpEv>) -> bool {
    exists|i: int| 0 <= i < t.len() && #[trigger] t[i] is Answered
}

/// A challenge was started only where one had been answered before. A connection with one path keeps this: the handshake that
/// validates the path shows its 1200 bytes (§14.1), so no second validation is due there (§8.2.1), and there is no other address to
/// ask. So it starts none at all (`lemma_unasked`).
#[verifier::opaque]
spec fn quiet(t: Seq<AmpEv>) -> bool {
    forall|i: int| 0 <= i < t.len() && #[trigger] t[i] is Started ==> trace_answered(t.take(i))
}

/// One more event keeps it, if it starts nothing or an answer is there.
proof fn lemma_quiet_push(t: Seq<AmpEv>, e: AmpEv)
    requires
        e is Started ==> trace_answered(t),
        quiet(t),
    ensures
        quiet(t.push(e)),
{
    reveal(quiet);
    let u = t.push(e);
    assert forall|i: int| 0 <= i < u.len() && #[trigger] u[i] is Started implies trace_answered(u.take(i)) by {
        if i < t.len() {
            assert(t[i] == u[i]);
            assert(u.take(i) =~= t.take(i));
        } else {
            assert(u.take(i) =~= t);
        }
    }
}

/// Such a history that was ever allowed started nothing and asked nothing: the first answer would be to a challenge started after an
/// answer.
proof fn lemma_unasked(t: Seq<AmpEv>)
    requires
        crate::api_spec::path_run::run_may(t),
        quiet(t),
    ensures
        crate::api_spec::path_run::val_run(t).challenge is None,
        forall|i: int| 0 <= i < t.len() ==> !(#[trigger] t[i] is Started) && !(t[i] is Asked) && !(t[i] is Answered),
    decreases t.len(),
{
    reveal(quiet);
    if t.len() > 0 {
        let d = t.drop_last();
        let n = d.len() as int;
        assert forall|i: int| 0 <= i < d.len() && #[trigger] d[i] is Started implies trace_answered(d.take(i)) by {
            assert(d[i] == t[i]);
            assert(d.take(i) =~= t.take(i));
        }
        lemma_unasked(d);
        assert(!(t[n] is Started)) by {
            if t[n] is Started {
                assert(t.take(n) =~= d);
                let k = choose|k: int| 0 <= k < d.len() && #[trigger] d[k] is Answered;
            }
        }
        let v = crate::api_spec::path_run::val_run(d);
        if let AmpEv::Answered(x) = t.last() {
            if crate::path::past_has(v.past, x) {
                let i = crate::api_spec::path_run::lemma_past_asked(d, x);
                assert(d[i] is Asked);
            }
        }
        assert forall|i: int| 0 <= i < t.len() implies !(#[trigger] t[i] is Started) && !(t[i] is Asked) && !(t[i] is Answered) by {
            if i < n {
                assert(d[i] == t[i]);
            }
        }
    }
}

spec fn path_wf(p: Path) -> bool {
    p.amp.wf() && p.past.wf() && p.sent.wf() && path_ok(p@) && p.responses.wf() && p.responses.cap_spec() == MAX_RESPONSES
}

/// A challenge sent, put in the ring.
proof fn lemma_ring_push(r: Seq<([u8; 8], bool)>, s: Seq<Seq<u8>>, x: ([u8; 8], bool))
    requires
        ring_data(r) == newest(s),
    ensures
        ring_data(past_push(r, x)) == newest(s.push(x.0@)),
{
    assert(ring_data(r).len() == r.len());
    assert forall|k: int| 0 <= k < r.len() implies #[trigger] r[k].0@ == newest(s)[k] by {
        assert(ring_data(r)[k] == r[k].0@);
    }
    assert(ring_data(past_push(r, x)) =~= newest(s.push(x.0@)));
}

/// A ring that is the newest sent has a data iff it is one of the newest sent.
pub proof fn lemma_recent_sent(p: SpecPath, d: [u8; 8])
    requires
        path_ok(p),
    ensures
        ({
            let s = asked_data(p.amp_trace);
            recent(p, d) <==> exists|k: int| 0 <= k < s.len() && s.len() - 1 - MAX_PAST <= k && #[trigger] s[k] == d@
        }),
{
    reveal(sent_told);
    let (r, s) = (p.sent, asked_data(p.amp_trace));
    let n = newest(s);
    assert(ring_data(r) == n);
    assert(ring_data(r).len() == r.len());
    if past_has(r, d) {
        let e = if r.contains((d, true)) { (d, true) } else { (d, false) };
        let j = choose|j: int| 0 <= j < r.len() && r[j] == e;
        assert(ring_data(r)[j] == d@);
        let k = j + s.len() - n.len();
        assert(s[k] == d@);
    }
    if exists|k: int| 0 <= k < s.len() && s.len() - 1 - MAX_PAST <= k && #[trigger] s[k] == d@ {
        let k = choose|k: int| 0 <= k < s.len() && s.len() - 1 - MAX_PAST <= k && #[trigger] s[k] == d@;
        let j = k - (s.len() - n.len());
        assert(n[j] == d@);
        assert(ring_data(r)[j] == r[j].0@);
        assert(r[j].0 =~= d);
        assert(r.contains(r[j]));
        assert(r[j] == (d, r[j].1));
    }
}

/// What a path sent among its newest is among the newest of its history.
pub proof fn lemma_recent_newest(p: SpecPath, d: [u8; 8])
    requires
        sent_told(p),
        recent(p, d),
    ensures
        newest(asked_data(p.amp_trace)).contains(d@),
{
    reveal(sent_told);
    let r = p.sent;
    let e = if r.contains((d, true)) { (d, true) } else { (d, false) };
    let j = choose|j: int| 0 <= j < r.len() && r[j] == e;
    assert(ring_data(r)[j] == d@);
}

/// The challenge out and sent is the newest sent.
pub proof fn lemma_answers_recent(p: SpecPath, data: [u8; 8])
    requires
        path_ok(p),
        answers(p, data),
    ensures
        recent(p, data),
{
    crate::api_spec::path_run::lemma_out_sent(p);
    let s = asked_data(p.amp_trace);
    assert(s[s.len() - 1] == data@);
    lemma_recent_sent(p, data);
}

spec fn tcount(s: Seq<Path>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        tcount(s.drop_last()) + if timed(s.last()@) {
            1nat
        } else {
            0
        }
    }
}

proof fn lemma_tcount_update(s: Seq<Path>, i: int, p: Path)
    requires
        0 <= i < s.len(),
        timed(s[i]@),
        !timed(p@),
    ensures
        tcount(s.update(i, p)) + 1 == tcount(s),
    decreases s.len(),
{
    let u = s.update(i, p);
    if i == s.len() - 1 {
        assert(u.drop_last() =~= s.drop_last());
    } else {
        assert(u.drop_last() =~= s.drop_last().update(i, p));
        lemma_tcount_update(s.drop_last(), i, p);
    }
}

impl SlotType for Path {

}

/// The paths of one connection, in the order they were added. Only `evict_for_new` removes one.
pub struct Paths {
    /// Made once with its `MAX_PATHS` slots.
    paths: CapVec<Path>,
    active: PathId,
    /// The first `nh` entries: every validated usable path, each once, the most recently validated last (§9.3.2
    /// fallback).
    hist: [PathId; MAX_PATHS],
    nh: usize,
    /// Per slot (`path_slot`), the least ID not yet used in it: an evicted path's ID never comes back.
    next: [PathId; MAX_PATHS],
    /// The evicted paths, each as it was when it left.
    retired: Ghost<Map<PathId, SpecPath>>,
    /// The first `nn`: the IDs of ours, of our length, that the peer used on any path, each once (`path_heard`).
    names: [[u8; 8]; MAX_HEARD],
    nn: usize,
}

/// The validation history `h` without `id` (each path is in it at most once).
pub open spec fn hist_drop(h: Seq<PathId>, id: PathId) -> Seq<PathId> {
    if h.contains(id) {
        h.remove(h.index_of(id))
    } else {
        h
    }
}

/// The validation history `h` once `id` is validated: `id` is its newest entry.
pub open spec fn hist_note(h: Seq<PathId>, id: PathId) -> Seq<PathId> {
    hist_drop(h, id).push(id)
}

/// `hist_drop` leaves `h`'s other entries, each once.
proof fn lemma_hist_drop(h: Seq<PathId>, id: PathId)
    requires
        h.no_duplicates(),
    ensures
        hist_drop(h, id).no_duplicates(),
        !hist_drop(h, id).contains(id),
        hist_drop(h, id).len() <= h.len(),
        forall|q: PathId| #[trigger] hist_drop(h, id).contains(q) <==> h.contains(q) && q != id,
{
    let d = hist_drop(h, id);
    if h.contains(id) {
        let n = h.index_of(id);
        assert(0 <= n < h.len() && h[n] == id);
        assert forall|k: int| 0 <= k < d.len() implies #[trigger] d[k] == h[if k < n { k } else { k + 1 }] && d[k] != id by {}
        assert forall|q: PathId| h.contains(q) && q != id implies #[trigger] d.contains(q) by {
            let k = choose|k: int| 0 <= k < h.len() && h[k] == q;
            assert(d[if k < n { k } else { k - 1 }] == q);
        }
    }
}

/// `hist_note`'s two newest entries.
proof fn lemma_hist_note(h: Seq<PathId>, id: PathId)
    requires
        h.no_duplicates(),
    ensures
        hist_note(h, id).no_duplicates(),
        hist_note(h, id).last() == id,
        hist_note(h, id).len() >= 2 <==> (h.len() >= 1 && h.last() != id) || h.len() >= 2,
        h.len() >= 1 && h.last() != id ==> hist_note(h, id)[hist_note(h, id).len() - 2] == h.last(),
        h.len() >= 2 && h.last() == id ==> hist_note(h, id)[hist_note(h, id).len() - 2] == h[h.len() - 2],
{
    lemma_hist_drop(h, id);
    if h.contains(id) {
        assert(h[h.index_of(id)] == id);
    }
}

/// Entries without repetition, all in `ids`, are no more than `ids` has.
proof fn lemma_distinct_len(h: Seq<PathId>, ids: Seq<PathId>)
    requires
        h.no_duplicates(),
        forall|q: PathId| #[trigger] h.contains(q) ==> ids.contains(q),
    ensures
        h.len() <= ids.len(),
{
    h.unique_seq_to_set();
    ids.lemma_cardinality_of_set();
    assert(h.to_set().subset_of(ids.to_set()));
    vstd::set_lib::lemma_len_subset(h.to_set(), ids.to_set());
}

/// `b` differs from `a` at most on path `id` and the validation history.
pub open spec fn kept(a: Paths, b: Paths, id: PathId) -> bool {
    &&& b.ids() == a.ids()
    &&& b.active_spec() == a.active_spec()
    &&& b.retired_spec() == a.retired_spec()
    &&& forall|q: PathId| q != id ==> #[trigger] b.path(q) == a.path(q)
}

/// `b` is `a` but for `lone`, which only goes.
pub open spec fn lone_off(a: SpecPath, b: SpecPath) -> bool {
    b == (SpecPath { lone: b.lone, ..a }) && (b.lone ==> a.lone)
}

/// `kept`, but that other paths may have stopped being `lone`.
pub open spec fn kept_lone(a: Paths, b: Paths, id: PathId) -> bool {
    &&& b.ids() == a.ids()
    &&& b.active_spec() == a.active_spec()
    &&& b.retired_spec() == a.retired_spec()
    &&& forall|q: PathId| q != id ==> lone_off(a.path(q), #[trigger] b.path(q))
}

pub proof fn lemma_kept_lone(a: Paths, b: Paths, id: PathId)
    requires
        kept(a, b, id),
    ensures
        kept_lone(a, b, id),
{
}

/// T7: a `Path`'s slot in the vector (rustc checks it, at the end of this file).
pub const PATH_BYTES: usize = 320;

/// T7: a path's bytes past its slot: its PATH_RESPONSE ring (MAX_RESPONSES slots of 16 bytes, allocated at once) and its two CIDs.
pub open spec fn path_heap(p: SpecPath) -> nat {
    16 * (MAX_RESPONSES as nat) + match p.dcid {
        Some(c) => c.len(),
        None => 0,
    } + match p.peer_used {
        Some(c) => c.len(),
        None => 0,
    }
}

/// T7: the most bytes the paths hold.
pub open spec fn paths_mem() -> nat {
    (MAX_PATHS as nat) * (PATH_BYTES as nat + 16 * (MAX_RESPONSES as nat) + 2 * (MAX_CID_LEN as nat))
}

impl Paths {
    /// T7: the vector's slots and each path's own buffers.
    pub closed spec fn heap_bytes(&self) -> nat {
        (PATH_BYTES as nat) * self.paths.cap() + crate::mem::sum_of(self.paths@, |p: Path| path_heap(p@))
    }

    /// What dropping the paths visits and frees (no `..`, as `Path::drop_work`): the vector's slots and its buffer, and
    /// each path's own.
    pub closed spec fn drop_work(&self) -> nat {
        let Paths { paths, active: _, hist: _, nh: _, retired: _, next: _, names: _, nn: _ } = *self;
        paths@.len() + 1 + crate::mem::sum_of(paths@, |p: Path| p.drop_work())
    }

    pub proof fn lemma_drop_work(&self)
        requires
            self.wf(),
        ensures
            self.drop_work() <= 129,
    {
        let m = MAX_RESPONSES as nat + 3;
        assert forall|i: int| 0 <= i < self.paths@.len() implies (|p: Path| p.drop_work())(
            #[trigger] self.paths@[i],
        ) <= m by {
            assert(path_wf(self.paths@[i]));
            Path::lemma_drop_work(&self.paths@[i]);
        }
        crate::mem::lemma_sum_of_le(self.paths@, |p: Path| p.drop_work(), m);
        let n = self.paths@.len();
        assert(MAX_PATHS == 16 && m == 7);
        assert(n * m <= 112) by (nonlinear_arith)
            requires
                n <= 16,
                m == 7,
        ;
    }

    pub proof fn lemma_heap(&self)
        requires
            self.wf(),
        ensures
            self.heap_bytes() <= paths_mem(),
    {
        let m = 16 * (MAX_RESPONSES as nat) + 2 * (MAX_CID_LEN as nat);
        assert forall|i: int| 0 <= i < self.paths@.len() implies (|p: Path| path_heap(p@))(
            #[trigger] self.paths@[i],
        ) <= m by {
            assert(path_wf(self.paths@[i]));
        }
        crate::mem::lemma_sum_of_le(self.paths@, |p: Path| path_heap(p@), m);
        let n = self.paths@.len();
        assert((PATH_BYTES as nat) * (MAX_PATHS as nat) + n * m <= (MAX_PATHS as nat) * (PATH_BYTES as nat + m)) by (nonlinear_arith)
            requires
                n <= MAX_PATHS,
        ;
    }

    pub closed spec fn ids(&self) -> Seq<PathId> {
        self.paths@.map_values(|p: Path| p.id)
    }

    pub open spec fn has(&self, id: PathId) -> bool {
        self.ids().contains(id)
    }

    pub open spec fn index_spec(&self, id: PathId) -> Option<usize> {
        if self.has(id) {
            Some((choose|i: int| 0 <= i < self.ids().len() && self.ids()[i] == id) as usize)
        } else {
            None
        }
    }

    /// The challenges started on path `id` so far, none if there never was one (`SpecPath::chals`).
    pub open spec fn chals(&self, id: PathId) -> Seq<(int, Seq<u8>)> {
        if self.ever(id) {
            self.path(id).chals
        } else {
            Seq::empty()
        }
    }

    /// The path with this id (meaningful when `ever(id)`): an evicted one as it was when it left.
    pub closed spec fn path(&self, id: PathId) -> SpecPath {
        match self.index_spec(id) {
            Some(i) => self.paths@[i as int]@,
            None => if self.retired@.contains_key(id) {
                self.retired@[id]
            } else {
                arbitrary()
            },
        }
    }

    /// The connection has, or had, a path with this id.
    pub open spec fn ever(&self, id: PathId) -> bool {
        self.has(id) || self.retired_spec().contains_key(id)
    }

    /// `insert` takes `id`: its slot is free and was never used under `id` or a larger ID.
    pub open spec fn fresh_id(&self, id: PathId) -> bool {
        &&& id <= path_id_max()
        &&& slot_free(*self, path_slot(id))
        &&& self.next_id(path_slot(id)) <= id
    }

    /// Slot `s` (below `MAX_PATHS`) takes no ID below this: one past the last it had, 0 before any.
    pub closed spec fn next_id(&self, s: PathId) -> PathId {
        self.next@[s as int]
    }

    pub open spec fn amp_trace(&self, id: PathId) -> Seq<AmpEv> {
        self.path(id).amp_trace
    }

    pub open spec fn budget_spec(&self, id: PathId) -> u64 {
        self.path(id).budget
    }

    /// Path `id` is validated, its MTU is not, and no challenge is underway.
    pub open spec fn mtu_due(&self, id: PathId) -> bool {
        self.path(id).state is Validated && !self.path(id).mtu_ok && self.path(id).challenge is None
    }

    pub open spec fn state_spec(&self, id: PathId) -> PathState {
        self.path(id).state
    }

    pub closed spec fn active_spec(&self) -> PathId {
        self.active
    }

    /// The validation history: every validated usable path, last the one validated, or that the peer was heard on (`follow`), most recently (RFC 9000 §9.3.2).
    pub closed spec fn hist_spec(&self) -> Seq<PathId> {
        if self.nh <= MAX_PATHS {
            self.hist@.take(self.nh as int)
        } else {
            Seq::empty()
        }
    }

    /// The evicted paths, each as it was when it left.
    pub closed spec fn retired_spec(&self) -> Map<PathId, SpecPath> {
        self.retired@
    }

    /// The newest entry of the validation history.
    pub open spec fn last_validated_spec(&self) -> Option<PathId> {
        if self.hist_spec().len() > 0 {
            Some(self.hist_spec().last())
        } else {
            None
        }
    }

    /// The entry before it.
    pub open spec fn prev_validated_spec(&self) -> Option<PathId> {
        if self.hist_spec().len() > 1 {
            Some(self.hist_spec()[self.hist_spec().len() - 2])
        } else {
            None
        }
    }

    /// The number of sent challenges awaiting a response: `on_timeout` lowers it.
    pub closed spec fn timed_count(&self) -> nat {
        tcount(self.paths@)
    }

    /// The connection has, or had, a second path.
    pub closed spec fn two_paths(&self) -> bool {
        self.paths@.len() >= 2 || exists|q: PathId| #[trigger] self.retired@.contains_key(q)
    }

    /// A challenge may be started on path `id`: there is another path, or the path's history has an answer, or its second
    /// validation is due (§8.2.1).
    pub open spec fn may_ask(&self, id: PathId) -> bool {
        self.two_paths() || trace_answered(self.amp_trace(id)) || self.mtu_due(id)
    }

    /// With one path, nothing was started on it unless something was answered there.
    closed spec fn lone_quiet(&self) -> bool {
        self.two_paths() || forall|i: int| 0 <= i < self.paths@.len() ==> quiet((#[trigger] self.paths@[i])@.amp_trace)
    }

    /// Two different paths are two.
    pub proof fn lemma_two_paths(&self, p: PathId, q: PathId)
        requires
            self.wf(),
            self.has(p),
            self.has(q),
            p != q,
        ensures
            self.two_paths(),
    {
        let i = self.lemma_has(p);
        let j = self.lemma_has(q);
    }

    /// The one path a connection ever had has no challenge started and none sent.
    pub proof fn lemma_lone_unasked(&self, id: PathId)
        requires
            self.wf(),
            self.has(id),
            forall|q: PathId| #[trigger] self.ever(q) ==> q == id,
        ensures
            forall|n: int| 0 <= n < self.amp_trace(id).len() ==> !(#[trigger] self.amp_trace(id)[n] is Started),
            forall|n: int| 0 <= n < self.amp_trace(id).len() ==> !(#[trigger] self.amp_trace(id)[n] is Asked),
    {
        let i = self.lemma_has(id);
        assert(!self.two_paths()) by {
            if self.paths@.len() >= 2 {
                self.lemma_index(0);
                self.lemma_index(1);
                assert(self.ever(self.paths@[0].id) && self.ever(self.paths@[1].id));
            }
            if exists|q: PathId| #[trigger] self.retired@.contains_key(q) {
                let q = choose|q: PathId| #[trigger] self.retired@.contains_key(q);
                assert(self.ever(q));
            }
        }
        let t = self.amp_trace(id);
        self.lemma_index(i);
        assert(quiet(self.paths@[i]@.amp_trace));
        assert(path_wf(self.paths@[i]));
        assert(crate::api_spec::path_run::run_may(t)) by {
            reveal(crate::api_spec::path_run::path_ran);
        }
        lemma_unasked(t);
    }

    pub closed spec fn wf(&self) -> bool {
        &&& self.lone_quiet()
        &&& self.paths.wf() && self.paths.cap() == MAX_PATHS
        &&& self.paths@.len() <= MAX_PATHS
        &&& forall|i: int, j: int|
            0 <= i < self.paths@.len() && 0 <= j < self.paths@.len() && #[trigger] self.paths@[i].id
                == #[trigger] self.paths@[j].id ==> i == j
        &&& forall|i: int| 0 <= i < self.paths@.len() ==> path_wf(#[trigger] self.paths@[i])
        &&& self.has(self.active)
        &&& self.retired_ok()
        &&& self.nh <= MAX_PATHS
        &&& self.hist_spec().no_duplicates()
        &&& forall|p: PathId| #[trigger] self.hist_spec().contains(p) <==> self.has(p) && usable(self.path(p))
        &&& self.heard_ok()
    }

    /// Each path's record matches its history of our IDs.
    #[verifier::opaque]
    closed spec fn heard_ok(&self) -> bool {
        &&& self.nn <= MAX_HEARD
        &&& forall|i: int, j: int| 0 <= i < j < self.nn ==> (#[trigger] self.names@[i])@ != (#[trigger] self.names@[j])@
        &&& forall|q: PathId| #[trigger] self.ever(q) ==> path_heard(self.names@, self.nn as int, self.path(q))
    }

    /// The ID `x` is one the table could not record: more than `MAX_HEARD` IDs of our length were heard.
    pub closed spec fn unrecorded(&self, x: Seq<u8>) -> bool {
        self.nn == MAX_HEARD && forall|k: int| 0 <= k < self.nn ==> #[trigger] self.names@[k]@ != x
    }

    /// `b` keeps `a`'s recorded IDs and every history; a path it adds has none.
    proof fn lemma_heard_same(a: Paths, b: Paths)
        requires
            a.heard_ok(),
            b.names == a.names,
            b.nn == a.nn,
            forall|q: PathId| #[trigger] b.ever(q) ==> a.ever(q) && b.path(q).heard == a.path(q).heard && b.path(q).peer_dcids
                == a.path(q).peer_dcids || b.path(q).heard == 0 && b.path(q).peer_dcids == Seq::<Seq<u8>>::empty(),
        ensures
            b.heard_ok(),
    {
        reveal(Paths::heard_ok);
        assert forall|q: PathId| #[trigger] b.ever(q) implies path_heard(b.names@, b.nn as int, b.path(q)) by {
            let p = b.path(q);
            if p.heard == 0 && p.peer_dcids == Seq::<Seq<u8>>::empty() {
                assert forall|k: u32| k < 32 && #[trigger] bit(p.heard, k) implies false by {
                    lemma_bit_zero(k);
                }
            } else {
                assert(a.ever(q) && path_heard(a.names@, a.nn as int, a.path(q)));
            }
        }
    }

    /// The evicted paths' IDs name no live path; no ID ever used is fresh, and live paths have distinct slots.
    closed spec fn retired_ok(&self) -> bool {
        &&& forall|q: PathId| #[trigger] self.retired@.contains_key(q) ==> !self.has(q) && path_ok(self.retired@[q])
            && self.retired@[q].id == q
        &&& forall|q: PathId| #[trigger] self.ever(q) ==> q < self.next@[path_slot(q) as int] || q == u64::MAX
        // A live path's ID is its slot's latest, so the next one is free once it leaves (`replace_path`).
        &&& forall|q: PathId| #[trigger] self.has(q) ==> self.next@[path_slot(q) as int] <= q + 1
        &&& forall|p: PathId, q: PathId| #[trigger] self.has(p) && #[trigger] self.has(q) && path_slot(p) == path_slot(q) ==> p == q
        &&& forall|s: int| 0 <= s < MAX_PATHS ==> self.next_used(s, #[trigger] self.next@[s])
    }

    /// A slot that takes no ID below `n` had the ID before `n` (or the connection had the last ID there is, which has none after it).
    closed spec fn next_used(&self, s: int, n: PathId) -> bool {
        n > 0 ==> self.ever((n - 1) as u64) && path_slot((n - 1) as u64) == s || self.ever(u64::MAX)
    }

    /// A slot that refuses an ID as used had an ID of a path of this connection last.
    pub proof fn lemma_next_used(&self, s: PathId)
        requires
            self.wf(),
            s < MAX_PATHS,
            self.next_id(s) > 0,
        ensures
            self.ever((self.next_id(s) - 1) as u64) && path_slot((self.next_id(s) - 1) as u64) == s || self.ever(u64::MAX),
    {
        assert(self.next_used(s as int, self.next@[s as int]));
    }

    proof fn lemma_index(&self, i: int)
        requires
            self.paths@.len() <= MAX_PATHS,
            forall|i: int, j: int|
                0 <= i < self.paths@.len() && 0 <= j < self.paths@.len() && #[trigger] self.paths@[i].id
                    == #[trigger] self.paths@[j].id ==> i == j,
            0 <= i < self.paths@.len(),
        ensures
            self.has(self.paths@[i].id),
            self.index_spec(self.paths@[i].id) == Some(i as usize),
            self.path(self.paths@[i].id) == self.paths@[i]@,
            self.ids()[i] == self.paths@[i].id,
    {
        let id = self.paths@[i].id;
        let s = self.ids();
        assert(s[i] == id);
        let c = choose|c: int| 0 <= c < s.len() && s[c] == id;
        assert(self.paths@[c].id == id);
    }

    /// Every path in the table is the view of some entry.
    proof fn lemma_has(&self, id: PathId) -> (i: int)
        requires
            self.paths@.len() <= MAX_PATHS,
            forall|i: int, j: int|
                0 <= i < self.paths@.len() && 0 <= j < self.paths@.len() && #[trigger] self.paths@[i].id
                    == #[trigger] self.paths@[j].id ==> i == j,
            self.has(id),
        ensures
            0 <= i < self.paths@.len(),
            self.paths@[i].id == id,
            self.index_spec(id) == Some(i as usize),
            self.path(id) == self.paths@[i]@,
    {
        let i = choose|i: int| 0 <= i < self.ids().len() && self.ids()[i] == id;
        self.lemma_index(i);
        i
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-9.3.2
    //# To protect the connection from failing due to such a spurious
    //# migration, an endpoint MUST revert to using the last validated peer
    //# address when validation of a new peer address fails.
    /// The most recent usable path of the whole history is its newest entry, and there is none only when no path is
    /// usable.
    pub proof fn lemma_fallback(&self)
        requires
            self.wf(),
        ensures
            crate::api_spec::p10a::fallback_target(self.hist_spec(), *self) == self.last_validated_spec(),
            self.last_validated_spec() is None ==> forall|q: PathId| #[trigger] self.has(q) ==> !usable(self.path(q)),
    {
        self.lemma_wf();
        reveal_with_fuel(crate::api_spec::p10a::fallback_target, 1);
        assert forall|q: PathId| self.last_validated_spec() is None && #[trigger] self.has(q) implies !usable(self.path(q)) by {
            assert(!self.hist_spec().contains(q));
        }
    }

    /// `last_homed`'s loop: the entries from `n` on have no connection ID.
    proof fn lemma_homed(&self, n: int)
        requires
            self.wf(),
            0 <= n <= self.hist_spec().len(),
            forall|k: int| n <= k < self.hist_spec().len() ==> (#[trigger] self.path(self.hist_spec()[k]).dcid) is None,
        ensures
            crate::api_spec::p10a::homed_target(self.hist_spec(), *self, *self) == crate::api_spec::p10a::homed_target(self.hist_spec().take(n), *self, *self),
        decreases self.hist_spec().len() - n,
    {
        let h = self.hist_spec();
        if n < h.len() {
            self.lemma_homed(n + 1);
            let t = h.take(n + 1);
            assert(t.drop_last() =~= h.take(n));
            assert(t.last() == h[n]);
            assert(self.path(h[n]).dcid is None);
        } else {
            assert(h.take(n) =~= h);
        }
    }

    /// The most recent usable path that has a connection ID to send under.
    pub fn last_homed(&self) -> (r: Option<PathId>)
        requires
            self.wf(),
        ensures
            r == crate::api_spec::p10a::homed_target(self.hist_spec(), *self, *self),
            r matches Some(q) ==> self.has(q) && usable(self.path(q)) && self.path(q).dcid is Some,
            r is None ==> forall|q: PathId| #[trigger] self.has(q) && usable(self.path(q)) ==> self.path(q).dcid is None,
    {
        proof { self.lemma_wf(); }
        let mut n = self.nh;
        while n > 0
            invariant
                self.wf(),
                n <= self.nh,
                self.nh <= MAX_PATHS,
                forall|k: int| n <= k < self.hist_spec().len() ==> (#[trigger] self.path(self.hist_spec()[k]).dcid) is None,
            decreases n,
        {
            let q = self.hist[n - 1];
            proof {
                self.lemma_wf();
                assert(self.hist_spec()[n - 1] == q);
                assert(self.hist_spec().contains(q));
            }
            if self.dcid(q).is_some() {
                proof {
                    self.lemma_homed(n as int);
                    let t = self.hist_spec().take(n as int);
                    assert(t.last() == q);
                }
                return Some(q);
            }
            n -= 1;
        }
        proof {
            self.lemma_homed(0);
            assert forall|q: PathId| #[trigger] self.has(q) && usable(self.path(q)) implies self.path(q).dcid is None by {
                assert(self.hist_spec().contains(q));
                let k = choose|k: int| 0 <= k < self.hist_spec().len() && self.hist_spec()[k] == q;
                assert(self.path(self.hist_spec()[k]).dcid is None);
            }
        }
        None
    }

    /// The invariant, as the rest of the crate sees it.
    pub proof fn lemma_wf(&self)
        requires
            self.wf(),
        ensures
            self.ids().len() <= MAX_PATHS,
            self.ids().no_duplicates(),
            self.has(self.active_spec()),
            self.last_validated_spec() matches Some(p) ==> self.has(p) && usable(self.path(p)),
            self.prev_validated_spec() matches Some(p) ==> self.has(p) && usable(self.path(p))
                && self.last_validated_spec() != Some(p),
            // §8.1 of every path instance there ever was: an evicted one never sent over its limit either.
            forall|q: PathId| #[trigger] self.ever(q) ==> path_ok(self.path(q)) && self.path(q).id == q,
            forall|q: PathId| #[trigger] self.retired_spec().contains_key(q) ==> !self.has(q),
            // An ID ever used is never fresh again; live paths have distinct slots.
            forall|q: PathId| #[trigger] self.fresh_id(q) ==> !self.ever(q),
            forall|p: PathId, q: PathId| #[trigger] self.has(p) && #[trigger] self.has(q) && path_slot(p) == path_slot(q) ==> p == q,
            // §9.3.2: the history is complete: each path in it is usable, and every usable path is in it, once.
            self.hist_spec().len() <= MAX_PATHS,
            self.hist_spec().no_duplicates(),
            forall|p: PathId| #[trigger] self.hist_spec().contains(p) <==> self.has(p) && usable(self.path(p)),
            forall|q: PathId| #[trigger] self.has(q) ==> path_ok(self.path(q)),
            forall|q: PathId| #[trigger] self.has(q) ==> self.path(q).id == q,
            forall|q: PathId|
                #[trigger] self.has(q) ==> is_subseq(
                    self.path(q).responses_taken,
                    self.path(q).challenges_rcvd,
                ),
    {
        let h = self.hist_spec();
        if h.len() > 0 {
            assert(h.contains(h[h.len() - 1]));
        }
        if h.len() > 1 {
            assert(h.contains(h[h.len() - 2]));
        }
        assert forall|q: PathId| #[trigger] self.has(q) implies path_ok(self.path(q))
            && self.path(q).id == q && is_subseq(
            self.path(q).responses_taken,
            self.path(q).challenges_rcvd,
        ) by {
            let i = self.lemma_has(q);
            assert(path_wf(self.paths@[i]));
            lemma_subseq_prefix(
                self.path(q).responses_taken,
                self.path(q).responses,
                self.path(q).challenges_rcvd,
            );
        }
    }

    /// `retired_ok` reads the IDs, `next` and the evicted paths alone.
    proof fn lemma_retired_same(a: Paths, b: Paths)
        requires
            a.retired_ok(),
            b.ids() == a.ids(),
            b.next == a.next,
            b.retired == a.retired,
        ensures
            b.retired_ok(),
            forall|q: PathId| #[trigger] b.ever(q) == a.ever(q),
    {
        assert forall|q: PathId| #[trigger] b.has(q) == a.has(q) by {}
        assert forall|q: PathId| #[trigger] b.ever(q) == a.ever(q) by {}
    }

    /// A path not in either table is the same in both when the evicted paths are.
    pub proof fn lemma_path_evicted(a: Paths, b: Paths, q: PathId)
        requires
            !a.has(q),
            !b.has(q),
            b.retired_spec() == a.retired_spec(),
        ensures
            b.path(q) == a.path(q),
    {
    }

    /// Entry `i` of `a` was replaced, keeping its id; `b` keeps the invariant and every other
    /// path.
    proof fn lemma_set(a: Paths, b: Paths, i: int)
        requires
            b.names == a.names,
            b.nn == a.nn,
            b.paths@[i].heard == a.paths@[i].heard,
            b.paths@[i].peer_dcids == a.paths@[i].peer_dcids,
            a.wf(),
            0 <= i < a.paths@.len(),
            b.paths.wf() && b.paths.cap() == a.paths.cap(),
            b.paths@.len() == a.paths@.len(),
            forall|k: int| 0 <= k < a.paths@.len() && k != i ==> b.paths@[k] == a.paths@[k],
            b.paths@[i].id == a.paths@[i].id,
            path_wf(b.paths@[i]),
            b.active == a.active,
            b.retired == a.retired,
            b.next == a.next,
            b.nh <= MAX_PATHS,
            // One event at most, which starts a challenge only where one may be (`lone_quiet`).
            a.two_paths() || b.paths@[i]@.amp_trace == a.paths@[i]@.amp_trace || b.paths@[i]@.amp_trace == a.paths@[i]@.amp_trace.push(
                b.paths@[i]@.amp_trace.last(),
            ) && (b.paths@[i]@.amp_trace.last() is Started ==> trace_answered(a.paths@[i]@.amp_trace)),
            ({
                let id = a.paths@[i].id;
                ||| b.hist_spec() == a.hist_spec() && usable(a.paths@[i]@) == usable(b.paths@[i]@)
                ||| b.hist_spec() == hist_note(a.hist_spec(), id) && usable(b.paths@[i]@)
                ||| b.hist_spec() == hist_drop(a.hist_spec(), id) && !usable(b.paths@[i]@)
            }),
        ensures
            b.wf(),
            kept(a, b, a.paths@[i].id),
            a.path(a.paths@[i].id) == a.paths@[i]@,
            b.path(a.paths@[i].id) == b.paths@[i]@,
    {
        Paths::lemma_set_kept(a, b, i);
        assert forall|q: PathId| #[trigger] b.ever(q) implies a.ever(q) && b.path(q).heard == a.path(q).heard && b.path(q).peer_dcids
            == a.path(q).peer_dcids by {
            assert(b.has(q) == a.has(q));
            assert(b.retired_spec() == a.retired_spec());
        }
        assert(a.heard_ok());
        Paths::lemma_heard_same(a, b);
        Paths::lemma_set_wf(a, b, i);
    }

    /// The part of `lemma_set` that reads no record.
    proof fn lemma_set_kept(a: Paths, b: Paths, i: int)
        requires
            a.wf(),
            0 <= i < a.paths@.len(),
            b.paths.wf() && b.paths.cap() == a.paths.cap(),
            b.paths@.len() == a.paths@.len(),
            forall|k: int| 0 <= k < a.paths@.len() && k != i ==> b.paths@[k] == a.paths@[k],
            b.paths@[i].id == a.paths@[i].id,
            b.active == a.active,
            b.retired == a.retired,
        ensures
            b.ids() == a.ids(),
            kept(a, b, a.paths@[i].id),
            a.path(a.paths@[i].id) == a.paths@[i]@,
            b.path(a.paths@[i].id) == b.paths@[i]@,
    {
        let id = a.paths@[i].id;
        assert(b.paths@ =~= a.paths@.update(i, b.paths@[i]));
        assert(b.ids() =~= a.ids());
        a.lemma_index(i);
        b.lemma_index(i);
        assert forall|q: PathId| q != id implies #[trigger] b.path(q) == a.path(q) by {
            if a.has(q) {
                let j = a.lemma_has(q);
                b.lemma_index(j);
            }
        }
    }

    /// `lemma_set` where the record was edited too.
    proof fn lemma_set_wf(a: Paths, b: Paths, i: int)
        requires
            b.heard_ok(),
            a.wf(),
            0 <= i < a.paths@.len(),
            b.paths.wf() && b.paths.cap() == a.paths.cap(),
            b.paths@.len() == a.paths@.len(),
            forall|k: int| 0 <= k < a.paths@.len() && k != i ==> b.paths@[k] == a.paths@[k],
            b.paths@[i].id == a.paths@[i].id,
            path_wf(b.paths@[i]),
            b.active == a.active,
            b.retired == a.retired,
            b.next == a.next,
            b.nh <= MAX_PATHS,
            // One event at most, which starts a challenge only where one may be (`lone_quiet`).
            a.two_paths() || b.paths@[i]@.amp_trace == a.paths@[i]@.amp_trace || b.paths@[i]@.amp_trace == a.paths@[i]@.amp_trace.push(
                b.paths@[i]@.amp_trace.last(),
            ) && (b.paths@[i]@.amp_trace.last() is Started ==> trace_answered(a.paths@[i]@.amp_trace)),
            ({
                let id = a.paths@[i].id;
                ||| b.hist_spec() == a.hist_spec() && usable(a.paths@[i]@) == usable(b.paths@[i]@)
                ||| b.hist_spec() == hist_note(a.hist_spec(), id) && usable(b.paths@[i]@)
                ||| b.hist_spec() == hist_drop(a.hist_spec(), id) && !usable(b.paths@[i]@)
            }),
        ensures
            b.wf(),
            kept(a, b, a.paths@[i].id),
            a.path(a.paths@[i].id) == a.paths@[i]@,
            b.path(a.paths@[i].id) == b.paths@[i]@,
    {
        let id = a.paths@[i].id;
        assert(b.paths@ =~= a.paths@.update(i, b.paths@[i]));
        assert(b.ids() =~= a.ids());
        a.lemma_index(i);
        b.lemma_index(i);
        assert(b.lone_quiet()) by {
            if !a.two_paths() {
                let (t, u) = (a.paths@[i]@.amp_trace, b.paths@[i]@.amp_trace);
                assert(quiet(t));
                if u != t {
                    lemma_quiet_push(t, u.last());
                }
                assert forall|k: int| 0 <= k < b.paths@.len() implies quiet((#[trigger] b.paths@[k])@.amp_trace) by {
                    if k != i {
                        assert(b.paths@[k] == a.paths@[k]);
                    }
                }
            }
        }
        assert forall|q: PathId| q != id implies #[trigger] b.path(q) == a.path(q) by {
            if a.has(q) {
                let j = a.lemma_has(q);
                b.lemma_index(j);
            }
        }
        assert forall|k: int| 0 <= k < b.paths@.len() implies path_wf(#[trigger] b.paths@[k]) by {
            if k != i {
                assert(b.paths@[k] == a.paths@[k]);
            }
        }
        Paths::lemma_retired_same(a, b);
        let (ha, hb) = (a.hist_spec(), b.hist_spec());
        lemma_hist_drop(ha, id);
        lemma_hist_note(ha, id);
        assert forall|p: PathId| #[trigger] hb.contains(p) <==> b.has(p) && usable(b.path(p)) by {
            assert(ha.contains(p) <==> a.has(p) && usable(a.path(p)));
            assert(hist_drop(ha, id).contains(p) <==> ha.contains(p) && p != id);
            if p != id {
                assert(b.path(p) == a.path(p));
                if hb == hist_note(ha, id) {
                    let d = hist_drop(ha, id);
                    if d.contains(p) {
                        let k = choose|k: int| 0 <= k < d.len() && d[k] == p;
                        assert(hb[k] == p);
                    }
                    if hb.contains(p) {
                        let k = choose|k: int| 0 <= k < hb.len() && hb[k] == p;
                        assert(d[k] == p);
                    }
                }
            } else if hb == hist_note(ha, id) {
                assert(hb[hb.len() - 1] == id);
            }
        }
    }

    /// Path `id` is being validated: it becomes the validation history's newest entry. O(MAX_PATHS).
    fn note_validated(&mut self, id: PathId)
        requires
            old(self).wf(),
            old(self).has(id),
        ensures
            final(self).paths == old(self).paths,
            final(self).active == old(self).active,
            final(self).retired == old(self).retired,
            final(self).names == old(self).names,
            final(self).nn == old(self).nn,
            final(self).next == old(self).next,
            final(self).nh <= MAX_PATHS,
            final(self).hist_spec() == hist_note(old(self).hist_spec(), id),
            final(self).last_validated_spec() == Some(id),
            final(self).prev_validated_spec() == if old(self).last_validated_spec() == Some(id) {
                old(self).prev_validated_spec()
            } else {
                old(self).last_validated_spec()
            },
    {
        let ghost h = self.hist_spec();
        self.forget_validated(id);
        proof {
            lemma_hist_drop(h, id);
            lemma_hist_note(h, id);
            let d = self.hist_spec();
            let e = d.push(id);
            assert forall|q: PathId| #[trigger] e.contains(q) implies self.ids().contains(q) by {
                if q != id {
                    let k = choose|k: int| 0 <= k < e.len() && e[k] == q;
                    assert(d[k] == q);
                    assert(d.contains(q));
                    assert(h.contains(q));
                    assert(old(self).has(q));
                }
            }
            lemma_distinct_len(e, self.ids());
        }
        let n = self.nh;
        self.hist[n] = id;
        self.nh = n + 1;
        proof {
            assert(self.hist_spec() =~= hist_note(h, id));
        }
    }

    /// Path `id` is no longer usable (its MTU probe failed): it leaves the validation history. O(MAX_PATHS).
    fn forget_validated(&mut self, id: PathId)
        requires
            old(self).nh <= MAX_PATHS,
            old(self).hist_spec().no_duplicates(),
        ensures
            final(self).paths == old(self).paths,
            final(self).active == old(self).active,
            final(self).retired == old(self).retired,
            final(self).names == old(self).names,
            final(self).nn == old(self).nn,
            final(self).next == old(self).next,
            final(self).nh <= MAX_PATHS,
            final(self).hist_spec() == hist_drop(old(self).hist_spec(), id),
    {
        let ghost h = self.hist_spec();
        let n = self.nh;
        let mut i: usize = 0;
        while i < n && self.hist[i] != id
            invariant
                *self == *old(self),
                n == self.nh <= MAX_PATHS,
                h == self.hist_spec(),
                i <= n,
                forall|k: int| 0 <= k < i ==> #[trigger] h[k] != id,
            decreases n - i,
        {
            i += 1;
        }
        if i == n {
            return;
        }
        let ghost at = i as int;
        proof {
            assert(h[at] == id);
            assert(h.index_of(id) == at);
        }
        while i + 1 < n
            invariant
                self.paths == old(self).paths,
                self.names == old(self).names,
                self.nn == old(self).nn,
                self.active == old(self).active,
                self.retired == old(self).retired,
                self.next == old(self).next,
                n == self.nh <= MAX_PATHS,
                h.len() == n,
                0 <= at <= i < n,
                forall|k: int| 0 <= k < at ==> #[trigger] self.hist@[k] == h[k],
                forall|k: int| at <= k < i ==> #[trigger] self.hist@[k] == h[k + 1],
                forall|k: int| i <= k < n ==> #[trigger] self.hist@[k] == h[k],
            decreases n - i,
        {
            let x = self.hist[i + 1];
            self.hist[i] = x;
            i += 1;
        }
        self.nh = n - 1;
        proof {
            assert(self.hist_spec() =~= h.remove(at));
        }
    }

    /// The entry index of a present path.
    fn find(&self, id: PathId) -> (i: usize)
        requires
            self.wf(),
            self.has(id),
        ensures
            i < self.paths@.len(),
            self.paths@[i as int].id == id,
            self.index_spec(id) == Some(i),
            self.path(id) == self.paths@[i as int]@,
    {
        proof {
            self.lemma_has(id);
        }
        let mut i: usize = 0;
        while i < self.paths.len()
            invariant
                self.wf(),
                self.has(id),
                i <= self.paths@.len(),
                forall|k: int| 0 <= k < i ==> (#[trigger] self.paths@[k]).id != id,
            decreases self.paths@.len() - i,
        {
            if self.paths.index(i).id == id {
                proof {
                    self.lemma_index(i as int);
                }
                return i;
            }
            i += 1;
        }
        proof {
            let j = self.lemma_has(id);
            assert(self.paths@[j].id == id);
        }
        0
    }

    fn fresh(id: PathId) -> (p: Path)
        ensures
            path_wf(p),
            p.id == id,
            p@ == fresh_path(id),
    {
        let p = Path {
            id,
            amp: AmpBudget::new(),
            state: PathState::Unvalidated,
            challenge: None,
            challenge_owed: false,
            mtu_ok: false,
            mtu_failed: false,
            responses: SmallQ::new(MAX_RESPONSES),
            dcid: None,
            peer_used: None,
            challenges_rcvd: Ghost(Seq::empty()),
            responses_taken: Ghost(Seq::empty()),
            dcids: Ghost(Seq::empty()),
            peer_dcids: Ghost(Seq::empty()),
            chals: Ghost(Seq::empty()),
            past: Past::new(),
            lost: 0,
            heard: 0,
            sent: Past::new(),
            lone: false,
        };
        proof {
            reveal(sent_told);
            assert(ring_data(p@.sent) =~= newest(asked_data(p@.amp_trace)));
            let f = Seq::<int>::empty();
            assert(subseq_at(Seq::<[u8; 8]>::empty() + Seq::<[u8; 8]>::empty(), Seq::empty(), f));
            assert(p@.amp_trace.len() == 0);
            assert(!validated_in(p@.amp_trace));
            assert(p@ =~= fresh_path(id));
            lemma_ran_new(p@);
        }
        p
    }

    pub fn new(first: PathId) -> (r: Paths)
        ensures
            r.wf(),
            r.ids() == seq![first],
            r.active_spec() == first,
            r.retired_spec() == Map::<PathId, SpecPath>::empty(),
            r.last_validated_spec() is None,
            r.hist_spec() == Seq::<PathId>::empty(),
            r.path(first) == fresh_path(first),
            forall|s: PathId| s < MAX_PATHS && s != path_slot(first) ==> #[trigger] r.next_id(s) == 0,
    {
        let mut paths: CapVec<Path> = CapVec::new(MAX_PATHS);
        paths.push(Paths::fresh(first));
        let mut next = [0u64; MAX_PATHS];
        next[(first % MAX_PATHS as u64) as usize] = if first < u64::MAX { first + 1 } else { first };
        let r = Paths {
            paths,
            active: first,
            hist: [0; MAX_PATHS],
            nh: 0,
            next,
            retired: Ghost(Map::empty()),
            names: [[0u8;8]; MAX_HEARD],
            nn: 0,
        };
        proof {
            reveal(Paths::heard_ok);
            assert(r.hist_spec().len() == 0);
            assert(r.ids() =~= seq![first]);
            r.lemma_index(0);
            assert forall|q: PathId| #[trigger] r.ever(q) implies path_heard(r.names@, r.nn as int, r.path(q)) by {
                assert(r.ids() =~= seq![first]);
                assert(q == first);
                assert forall|k: u32| k < 32 && #[trigger] bit(r.path(q).heard, k) implies false by {
                    lemma_bit_zero(k);
                }
            }
            assert(r.lone_quiet()) by {
                reveal(quiet);
                assert(r.paths@[0]@.amp_trace.len() == 0);
            }
            assert forall|q: PathId| #[trigger] r.has(q) implies q == first by {
                let j = r.lemma_has(q);
            }
        }
        r
    }

    pub fn index(&self, id: PathId) -> (r: Option<usize>)
        requires
            self.wf(),
        ensures
            r == self.index_spec(id),
            r is Some <==> self.has(id),
            r matches Some(i) ==> i < self.ids().len() && self.ids()[i as int] == id,
    {
        let mut i: usize = 0;
        while i < self.paths.len()
            invariant
                self.wf(),
                i <= self.paths@.len(),
                forall|k: int| 0 <= k < i ==> (#[trigger] self.paths@[k]).id != id,
            decreases self.paths@.len() - i,
        {
            if self.paths.index(i).id == id {
                proof {
                    self.lemma_index(i as int);
                }
                return Some(i);
            }
            i += 1;
        }
        proof {
            if self.has(id) {
                let j = self.lemma_has(id);
                assert(self.paths@[j].id == id);
            }
        }
        None
    }

    /// Whether `insert` would take `id` in a table with room. O(MAX_PATHS).
    fn is_fresh(&self, id: PathId) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == self.fresh_id(id),
    {
        let s = id % MAX_PATHS as u64;
        if id > 0xffff_ffff || self.next[s as usize] > id {
            return false;
        }
        let mut i: usize = 0;
        while i < self.paths.len()
            invariant
                self.wf(),
                i <= self.paths@.len(),
                s == path_slot(id),
                forall|k: int| 0 <= k < i ==> path_slot((#[trigger] self.paths@[k]).id) != s,
            decreases self.paths@.len() - i,
        {
            if self.paths.index(i).id % MAX_PATHS as u64 == s {
                proof {
                    self.lemma_index(i as int);
                }
                return false;
            }
            i += 1;
        }
        proof {
            assert forall|q: PathId| #[trigger] self.has(q) implies path_slot(q) != s by {
                let j = self.lemma_has(q);
            }
        }
        true
    }

    /// Add a path; false when the table is full, or `id` is not fresh (its slot in use, or the ID used before).
    pub fn insert(&mut self, id: PathId) -> (ok: bool)
        requires
            old(self).wf(),
            !old(self).has(id),
        ensures
            final(self).wf(),
            ok == (old(self).ids().len() < MAX_PATHS && old(self).fresh_id(id)),
            ok ==> {
                &&& !old(self).ever(id)
                &&& forall|q: PathId| #[trigger] final(self).ever(q) == (old(self).ever(q) || q == id)
                &&& final(self).ids() == old(self).ids().push(id)
                &&& final(self).active_spec() == old(self).active_spec()
                &&& final(self).retired_spec() == old(self).retired_spec()
                &&& final(self).last_validated_spec() == old(self).last_validated_spec()
                &&& final(self).hist_spec() == old(self).hist_spec()
                &&& final(self).path(id) == fresh_path(id)
                &&& forall|q: PathId| q != id ==> #[trigger] final(self).path(q) == old(self).path(
                    q,
                )
                &&& forall|s: PathId| s < MAX_PATHS ==> #[trigger] final(self).next_id(s) == if s == path_slot(id) {
                    (id + 1) as u64
                } else {
                    old(self).next_id(s)
                }
            },
            !ok ==> *final(self) == *old(self),
    {
        if self.paths.len() >= MAX_PATHS || !self.is_fresh(id) {
            return false;
        }
        let ghost a = *self;
        self.paths.push(Paths::fresh(id));
        self.next[(id % MAX_PATHS as u64) as usize] = id + 1;
        proof {
            let n = a.paths@.len() as int;
            assert(self.ids() =~= a.ids().push(id));
            assert forall|i: int, j: int|
                0 <= i < self.paths@.len() && 0 <= j < self.paths@.len()
                    && #[trigger] self.paths@[i].id == #[trigger] self.paths@[j].id implies i
                == j by {
                if i < n && j == n {
                    assert(a.ids()[i] == id);
                }
                if j < n && i == n {
                    assert(a.ids()[j] == id);
                }
            }
            self.lemma_index(n);
            // Beside the active path: two.
            assert(self.lone_quiet()) by {
                let j = a.lemma_has(a.active);
            }
            assert forall|q: PathId| q != id implies #[trigger] self.path(q) == a.path(q) by {
                if a.has(q) {
                    let j = a.lemma_has(q);
                    self.lemma_index(j);
                } else {
                    assert(!self.has(q));
                }
            }
            assert forall|q: PathId| #[trigger] self.has(q) == (a.has(q) || q == id) by {
                if self.has(q) {
                    let j = self.lemma_has(q);
                    if j < n {
                        a.lemma_index(j);
                    }
                }
                if a.has(q) {
                    let j = a.lemma_has(q);
                    self.lemma_index(j);
                }
            }
            assert(!a.ever(id));
            assert(self.heard_ok()) by {
                assert forall|q: PathId| #[trigger] self.ever(q) implies a.ever(q) && self.path(q).heard == a.path(q).heard && self.path(q).peer_dcids
                    == a.path(q).peer_dcids || self.path(q).heard == 0 && self.path(q).peer_dcids == Seq::<Seq<u8>>::empty() by {
                    if q != id {
                        assert(a.ever(q));
                        assert(self.path(q) == a.path(q));
                    } else {
                        assert(self.path(q) == fresh_path(id));
                    }
                }
                Paths::lemma_heard_same(a, *self);
            }
            assert(self.retired_ok()) by {
                assert forall|q: PathId| #[trigger] self.ever(q) implies q < self.next@[path_slot(q) as int] || q == u64::MAX by {
                    if q != id {
                        assert(a.ever(q));
                    }
                }
            }
            let j = a.lemma_has(a.active);
            self.lemma_index(j);
            assert(self.hist_spec() == a.hist_spec());
            assert forall|p: PathId| #[trigger] self.hist_spec().contains(p) <==> self.has(p) && usable(self.path(p)) by {
                assert(a.hist_spec().contains(p) <==> a.has(p) && usable(a.path(p)));
                if p == id {
                    assert(self.path(p) == fresh_path(id));
                } else if a.has(p) {
                    let j = a.lemma_has(p);
                    self.lemma_index(j);
                } else {
                    assert(!self.has(p));
                }
            }
            assert forall|k: int| 0 <= k < self.paths@.len() implies path_wf(
                #[trigger] self.paths@[k],
            ) by {
                if k < n {
                    assert(self.paths@[k] == a.paths@[k]);
                }
            }
        }
        true
    }

    /// `b` is `a` without entry `n`: entry `k` was entry `k`, or `k + 1` past the gap (split from `lemma_removed` for the
    /// rlimit).
    proof fn lemma_removed_at(a: Paths, b: Paths, n: int)
        requires
            a.wf(),
            0 <= n < a.paths@.len(),
            b.paths.wf() && b.paths.cap() == a.paths.cap(),
            b.paths@ == a.paths@.remove(n),
        ensures
            b.paths@.len() == a.paths@.len() - 1,
            forall|i: int, j: int|
                0 <= i < b.paths@.len() && 0 <= j < b.paths@.len() && #[trigger] b.paths@[i].id
                    == #[trigger] b.paths@[j].id ==> i == j,
            forall|k: int| 0 <= k < b.paths@.len() ==> #[trigger] b.paths@[k] == a.paths@[if k < n { k } else { k + 1 }]
                && b.paths@[k].id != a.paths@[n].id && path_wf(b.paths@[k]),
    {
    }

    /// `b` is `a` without entry `n`: every other path is there, as it was.
    #[verifier::spinoff_prover]
    proof fn lemma_removed(a: Paths, b: Paths, n: int)
        requires
            a.wf(),
            0 <= n < a.paths@.len(),
            b.paths.wf() && b.paths.cap() == a.paths.cap(),
            b.paths@ == a.paths@.remove(n),
            b.retired@ == a.retired@.insert(a.ids()[n], a.paths@[n]@),
        ensures
            b.paths@.len() == a.paths@.len() - 1,
            forall|i: int, j: int|
                0 <= i < b.paths@.len() && 0 <= j < b.paths@.len() && #[trigger] b.paths@[i].id
                    == #[trigger] b.paths@[j].id ==> i == j,
            forall|k: int| 0 <= k < b.paths@.len() ==> path_wf(#[trigger] b.paths@[k]),
            !b.has(a.ids()[n]),
            forall|q: PathId| q != a.ids()[n] ==> #[trigger] b.has(q) == a.has(q),
            forall|q: PathId| #[trigger] b.path(q) == a.path(q),
    {
        let v = a.ids()[n];
        a.lemma_index(n);
        Paths::lemma_removed_at(a, b, n);
        assert forall|q: PathId| q != v implies #[trigger] b.has(q) == a.has(q) && b.path(q) == a.path(q) by {
            if a.has(q) {
                let j = a.lemma_has(q);
                let k = if j < n { j } else { j - 1 };
                assert(b.paths@[k] == a.paths@[j]);
                b.lemma_index(k);
            } else if b.has(q) {
                let k = b.lemma_has(q);
                a.lemma_index(if k < n { k } else { k + 1 });
            }
        }
        assert(!b.has(v)) by {
            if b.has(v) {
                let k = b.lemma_has(v);
            }
        }
        assert(b.path(v) == a.path(v));
    }

    /// Entry `i`, neither active nor the last validated, leaves the table and the validation history; its state as it was stays readable under its ID
    /// (`path`), which no later path takes, so §8.1 and §9.5 speak of it still. O(MAX_PATHS).
    #[verifier::spinoff_prover]
    fn evict_at(&mut self, i: usize, Tracked(b): Tracked<&mut Budget>)
        requires
            old(b).n() >= c_evict_at(),
            old(self).wf(),
            i < old(self).paths@.len(),
            crate::api_spec::p10a::evict_ok(*old(self), old(self).ids()[i as int]),
        ensures
            final(b).asked() <= old(b).asked(),
            old(b).n() - final(b).n() <= c_evict_at(),
            final(self).wf(),
            final(self).next == old(self).next,
            final(self).ids() == old(self).ids().remove(i as int),
            !final(self).has(old(self).ids()[i as int]),
            final(self).active_spec() == old(self).active_spec(),
            final(self).hist_spec() == hist_drop(old(self).hist_spec(), old(self).ids()[i as int]),
            final(self).retired_spec() == old(self).retired_spec().insert(
                old(self).ids()[i as int], old(self).path(old(self).ids()[i as int])),
            forall|q: PathId| #[trigger] final(self).ever(q) == old(self).ever(q),
            forall|q: PathId|
                q != old(self).ids()[i as int] ==> #[trigger] final(self).has(q) == old(self).has(q),
            forall|q: PathId| #[trigger] final(self).path(q) == old(self).path(q),
    {
        let ghost a = *self;
        let ghost n = i as int;
        let ghost v = a.ids()[n];
        proof {
            a.lemma_index(n);
            assert(path_wf(a.paths@[n]));
        }
        self.retired = Ghost(self.retired@.insert(v, a.paths@[n]@));
        tick(Tracked(b), 3 + MAX_PATHS as u64);
        let id = self.paths.index(i).id;
        self.forget_validated(id);
        proof {
            assert(id == v);
            lemma_hist_drop(a.hist_spec(), v);
        }
        let _ = self.paths.remove_b(i, Tracked(b));
        proof {
            assert(self.paths@ == a.paths@.remove(n));
            assert(self.ids() =~= a.ids().remove(n));
            Paths::lemma_removed(a, *self, n);
            assert(self.lone_quiet()) by {
                assert(self.retired@.contains_key(v));
            }
            assert(self.retired_ok()) by {
                assert forall|q: PathId| #[trigger] self.ever(q) == a.ever(q) by {}
            }
            assert(self.hist_spec() == hist_drop(a.hist_spec(), v));
            assert(self.heard_ok()) by {
                assert forall|q: PathId| #[trigger] self.ever(q) implies a.ever(q) && self.path(q) == a.path(q) by {}
                Paths::lemma_heard_same(a, *self);
            }
            assert forall|p: PathId| #[trigger] self.hist_spec().contains(p) <==> self.has(p) && usable(self.path(p)) by {
                assert(a.hist_spec().contains(p) <==> a.has(p) && usable(a.path(p)));
                assert(self.hist_spec().contains(p) <==> a.hist_spec().contains(p) && p != v);
                if p != v {
                    assert(self.has(p) == a.has(p) && self.path(p) == a.path(p));
                }
            }
        }
    }

    /// The path of a new address, `v + MAX_PATHS`, replaces the evictable path `v` in its slot. O(MAX_PATHS).
    #[verifier::spinoff_prover]
    pub fn replace_path(&mut self, v: PathId, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            crate::api_spec::p10a::evict_ok(*old(self), v),
            v + MAX_PATHS <= path_id_max(),
            old(b).n() >= c_replace_path(),
        ensures
            final(b).asked() <= old(b).asked() + crate::ask::m_new_path(),
            old(b).n() - final(b).n() <= c_replace_path(),
            final(self).wf(),
            paths_replace(*old(self), *final(self), v),
            final(self).retired_spec() == old(self).retired_spec().insert(v, old(self).path(v)),
            forall|p: PathId| #[trigger] final(self).ever(p) == (old(self).ever(p) || p == v + MAX_PATHS),
    {
        let ghost a = *self;
        let ghost q = (v + MAX_PATHS) as u64;
        tick(Tracked(b), 2 * MAX_PATHS as u64);
        let i = self.find(v);
        proof {
            self.lemma_wf();
            assert(a.ids()[i as int] == v);
            assert forall|j: int| 0 <= j < a.ids().len() && #[trigger] a.ids()[j] == v implies j == i by {
                a.lemma_index(j);
                a.lemma_index(i as int);
            }
            assert(a.ids().index_of(v) == i);
            assert(path_slot(q) == path_slot(v)) by {
                assert(MAX_PATHS == 16);
                assert((v + 16) % 16 == v % 16) by (nonlinear_arith);
            }
            assert(!a.ever(q)) by {
                assert(a.next@[path_slot(v) as int] <= v + 1);
            }
        }
        self.evict_at(i, Tracked(b));
        let ghost e = *self;
        proof {
            assert(!e.has(q) && !e.ever(q));
            assert(e.fresh_id(q)) by {
                assert forall|p: PathId| #[trigger] e.has(p) implies path_slot(p) != path_slot(q) by {
                    assert(a.has(p) && a.has(v));
                }
            }
        }
        proof { Budget::ask(b, crate::ask::m_new_path()); }
        let ok = self.insert(v + MAX_PATHS as u64);
        assert(ok);
    }

    /// §8.1 holds nothing back from a validated address.
    pub proof fn lemma_budget_valid(&self, id: PathId)
        requires
            self.wf(),
            self.has(id),
            self.state_spec(id) is Validated,
        ensures
            self.budget_spec(id) == u64::MAX,
    {
        let i = self.index_spec(id)->0 as int;
        assert(self.ids()[i] == id);
        assert(path_wf(self.paths@[i]));
        AmpBudget::lemma_budget_valid(&self.paths@[i].amp);
    }

    /// Path `id`'s budget is open while, unvalidated, it received more than a third of what it sent (§8.1).
    pub proof fn lemma_budget_open(&self, id: PathId)
        requires
            self.wf(),
            self.has(id),
            !validated_in(self.path(id).amp_trace),
            sent_sum(self.path(id).amp_trace) < 3 * recv_sum(self.path(id).amp_trace),
            recv_sum(self.path(id).amp_trace) <= u64::MAX / 4,
        ensures
            self.path(id).budget > 0,
            self.path(id).budget == 3 * recv_sum(self.path(id).amp_trace) - sent_sum(self.path(id).amp_trace),
    {
        let i = self.index_spec(id)->0 as int;
        assert(self.ids()[i] == id);
        assert(path_wf(self.paths@[i]));
        AmpBudget::lemma_budget_open(&self.paths@[i].amp);
    }

    /// A challenge owed is one pending.
    pub proof fn lemma_owed_asked(&self, id: PathId)
        requires
            self.wf(),
            self.has(id),
        ensures
            self.path(id).owed ==> self.path(id).challenge is Some,
    {
        let i = self.index_spec(id)->0 as int;
        assert(self.ids()[i] == id);
        assert(path_wf(self.paths@[i]));
    }

    /// A path's state is what its history says.
    pub proof fn lemma_val(&self, id: PathId)
        requires
            self.wf(),
            self.ever(id),
        ensures
            val_of(self.path(id)) == val_run(self.path(id).amp_trace),
    {
        reveal(path_ran);
        if self.has(id) {
            let i = self.index_spec(id)->0 as int;
            assert(self.ids()[i] == id);
            assert(path_wf(self.paths@[i]));
        } else {
            assert(self.retired@.contains_key(id));
        }
    }

    /// Paths with one history have one budget on each path held.
    pub proof fn lemma_budget_same(&self, o: Paths, id: PathId)
        requires
            self.wf(),
            o.wf(),
            self.has(id),
            o.has(id),
            crate::api_spec::path_heard::tr_same(*self, o),
        ensures
            self.budget_spec(id) == o.budget_spec(id),
    {
        let i = self.index_spec(id)->0 as int;
        let j = o.index_spec(id)->0 as int;
        assert(self.ids()[i] == id && o.ids()[j] == id);
        assert(path_wf(self.paths@[i]) && path_wf(o.paths@[j]));
        assert(self.ever(id) && o.ever(id));
        assert(crate::api_spec::path_heard::tr(o, id) == crate::api_spec::path_heard::tr(*self, id)) by {
            reveal(crate::api_spec::path_heard::tr_same);
        }
        self.paths@[i].amp.lemma_budget_of_trace(&o.paths@[j].amp);
    }

    /// Path `id`'s budget, before its address is validated, is what its history leaves (§8.1).
    pub proof fn lemma_budget_is(&self, id: PathId)
        requires
            self.wf(),
            self.has(id),
            !validated_in(self.path(id).amp_trace),
        ensures
            ({
                let (p, t) = (self.path(id), self.path(id).amp_trace);
                p.budget == 3 * recv_sum(t) - sent_sum(t) || p.budget == u64::MAX - sent_sum(t)
            }),
    {
        let i = self.index_spec(id)->0 as int;
        assert(self.ids()[i] == id);
        assert(path_wf(self.paths@[i]));
        crate::amp::AmpBudget::lemma_budget_is(&self.paths@[i].amp);
    }

    /// A validated path's budget holds nothing back, however much went to it (§8.1 limits what goes "Prior to validating").
    pub proof fn lemma_free(&self, id: PathId)
        requires
            self.wf(),
            self.has(id),
            self.path(id).state is Validated,
        ensures
            self.path(id).budget == u64::MAX,
            validated_in(self.path(id).amp_trace),
            val_of(self.path(id)) == val_run(self.path(id).amp_trace),
            self.path(id).dcid matches Some(c) ==> c.len() <= MAX_CID_LEN,
    {
        reveal(path_ran);
        let i = self.index_spec(id)->0 as int;
        assert(self.ids()[i] == id);
        assert(path_wf(self.paths@[i]));
        self.paths@[i].amp.lemma_budget_free();
    }

    /// A path that is validated or has a budget has room by its history (§8.1).
    pub proof fn lemma_room_of(&self, id: PathId)
        requires
            self.wf(),
            self.has(id),
            self.path(id).state is Validated || self.path(id).budget > 0,
        ensures
            crate::amp::has_room(self.path(id).amp_trace),
            crate::api_spec::path_run::run_may(self.path(id).amp_trace),
    {
        reveal(path_ran);
        let i = self.index_spec(id)->0 as int;
        assert(self.ids()[i] == id);
        assert(path_wf(self.paths@[i]));
        if !(self.path(id).state is Validated) {
            AmpBudget::lemma_budget_room(&self.paths@[i].amp);
        }
    }

    /// A path whose budget is under `n` has no room for `n` by its history (§8.1).
    pub proof fn lemma_lacks_room(&self, id: PathId, n: nat)
        requires
            self.wf(),
            self.has(id),
            self.path(id).budget < n <= u64::MAX,
        ensures
            crate::amp::lacks_room(self.path(id).amp_trace, n),
    {
        let i = self.index_spec(id)->0 as int;
        assert(self.ids()[i] == id);
        assert(path_wf(self.paths@[i]));
        AmpBudget::lemma_budget_lacks(&self.paths@[i].amp, n);
    }

    /// A datagram of `n` bytes arrived on path `id` (§8.1, per path).
    pub fn on_recv(&mut self, id: PathId, n: u64)
        requires
            old(self).wf(),
            old(self).has(id),
        ensures
            final(self).wf(),
            kept(*old(self), *final(self), id),
            final(self).last_validated_spec() == old(self).last_validated_spec(),
            final(self).hist_spec() == old(self).hist_spec(),
            final(self).path(id) == (SpecPath {
                amp_trace: old(self).path(id).amp_trace.push(AmpEv::Recv(n as nat)),
                budget: final(self).path(id).budget,
                ..old(self).path(id)
            }),
    {
        proof { reveal(sent_told); }
        let i = self.find(id);
        let ghost a = *self;
        self.paths.at_mut(i).amp.on_recv(n);
        proof {
            let t = a.paths@[i as int].amp.trace();
            assert(t.push(AmpEv::Recv(n as nat)).drop_last() =~= t);
            assert(path_wf(a.paths@[i as int]));
            lemma_ran_step(a.paths@[i as int]@, self.paths@[i as int]@, AmpEv::Recv(n as nat));
            Paths::lemma_set(a, *self, i as int);
        }
    }

    /// Nothing was sent on path `id` yet; asked while §8.1 limits what may.
    pub fn unsent(&self, id: PathId) -> (b: bool)
        requires
            self.wf(),
            self.has(id),
        ensures
            self.budget_spec(id) < u64::MAX ==> b == (sent_sum(self.amp_trace(id)) == 0),
    {
        let i = self.find(id);
        proof {
            assert(path_wf(self.paths@[i as int]));
        }
        self.paths.index(i).amp.unsent()
    }

    /// How many bytes may be sent on path `id` now.
    pub fn budget(&self, id: PathId) -> (b: u64)
        requires
            self.wf(),
            self.has(id),
        ensures
            b == self.budget_spec(id),
            !validated_in(self.amp_trace(id)) ==> sent_sum(self.amp_trace(id)) + b <= 3
                * recv_sum(self.amp_trace(id)),
    {
        let i = self.find(id);
        proof {
            assert(path_wf(self.paths@[i as int]));
        }
        self.paths.index(i).amp.budget()
    }

    /// `n` bytes were sent on path `id`, within its budget.
    pub fn on_sent(&mut self, id: PathId, n: u64)
        requires
            old(self).wf(),
            old(self).has(id),
            n <= old(self).budget_spec(id),
        ensures
            final(self).wf(),
            kept(*old(self), *final(self), id),
            final(self).last_validated_spec() == old(self).last_validated_spec(),
            final(self).hist_spec() == old(self).hist_spec(),
            final(self).path(id) == (SpecPath {
                amp_trace: old(self).path(id).amp_trace.push(AmpEv::Sent(n as nat)),
                budget: final(self).path(id).budget,
                lone: false,
                ..old(self).path(id)
            }),
            final(self).path(id).budget <= old(self).path(id).budget,
            amp_ok(final(self).amp_trace(id)),
    {
        proof { reveal(sent_told); }
        let i = self.find(id);
        let ghost a = *self;
        proof {
            assert(path_wf(self.paths@[i as int]));
        }
        self.paths.at_mut(i).amp.on_sent(n);
        self.paths.at_mut(i).lone = false;
        proof {
            let t = a.paths@[i as int].amp.trace();
            assert(t.push(AmpEv::Sent(n as nat)).drop_last() =~= t);
            lemma_ran_step(a.paths@[i as int]@, self.paths@[i as int]@, AmpEv::Sent(n as nat));
            Paths::lemma_set(a, *self, i as int);
        }
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-14.1
    //# Sending UDP datagrams of this size ensures that the network path
    //# supports a reasonable Path Maximum Transmission Unit (PMTU), in both
    //# directions.
    /// The handshake validated path `id` (§8.1). Its MTU is validated too: the Initial
    /// datagrams on it were at least 1200 bytes each way (§14.1). PATH_RESPONSEs validate
    /// through `on_response`.
    pub fn set_validated(&mut self, id: PathId)
        requires
            old(self).wf(),
            old(self).has(id),
            // No narrow challenge went there before (`path_run::ask_fits`).
            crate::api_spec::path_run::asks_wide(old(self).amp_trace(id)),
        ensures
            final(self).wf(),
            kept(*old(self), *final(self), id),
            final(self).last_validated_spec() == Some(id),
            final(self).prev_validated_spec() == if old(self).last_validated_spec() == Some(id) {
                old(self).prev_validated_spec()
            } else {
                old(self).last_validated_spec()
            },
            final(self).hist_spec() == hist_note(old(self).hist_spec(), id),
            final(self).path(id) == (SpecPath {
                state: PathState::Validated,
                amp_trace: old(self).path(id).amp_trace.push(AmpEv::Validated),
                budget: final(self).path(id).budget,
                mtu_ok: true,
                mtu_failed: false,
                ..old(self).path(id)
            }),
    {
        proof { reveal(sent_told); }
        let i = self.find(id);
        let ghost a = *self;
        proof {
            assert(path_wf(self.paths@[i as int]));
        }
        self.note_validated(id);
        self.paths.at_mut(i).amp.validate();
        self.paths.at_mut(i).state = PathState::Validated;
        self.paths.at_mut(i).mtu_ok = true;
        self.paths.at_mut(i).mtu_failed = false;
        proof {
            let t = a.paths@[i as int].amp.trace();
            assert(t.push(AmpEv::Validated).drop_last() =~= t);
            lemma_ran_step(a.paths@[i as int]@, self.paths@[i as int]@, AmpEv::Validated);
            Paths::lemma_set(a, *self, i as int);
        }
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-19.17
    //# The recipient of this frame MUST generate a PATH_RESPONSE frame
    //# (Section 19.18) containing the same Data value.
    /// A PATH_CHALLENGE with `data` arrived on path `id`: its response is owed, unless
    /// `MAX_RESPONSES` are already owed (then it is dropped; the peer retransmits).
    pub fn on_challenge(&mut self, id: PathId, data: [u8; 8])
        requires
            old(self).wf(),
            old(self).has(id),
        ensures
            final(self).wf(),
            kept(*old(self), *final(self), id),
            final(self).last_validated_spec() == old(self).last_validated_spec(),
            final(self).hist_spec() == old(self).hist_spec(),
            final(self).path(id) == (SpecPath {
                responses: if old(self).path(id).responses.len() < MAX_RESPONSES {
                    old(self).path(id).responses.push(data)
                } else {
                    old(self).path(id).responses
                },
                challenges_rcvd: old(self).path(id).challenges_rcvd.push(data),
                amp_trace: old(self).path(id).amp_trace.push(AmpEv::Challenged(data)),
                ..old(self).path(id)
            }),
    {
        proof { reveal(sent_told); }
        let i = self.find(id);
        let ghost a = *self;
        proof {
            assert(path_wf(self.paths@[i as int]));
        }
        let ghost t = self.paths@[i as int].responses_taken@;
        let ghost r = self.paths@[i as int].responses@;
        let ghost c = self.paths@[i as int].challenges_rcvd@;
        if self.paths.index(i).responses.len() < MAX_RESPONSES {
            self.paths.at_mut(i).responses.push(data);
            proof {
                lemma_subseq_push_both(t + r, c, data);
                assert(t + r.push(data) =~= (t + r).push(data));
            }
        } else {
            proof {
                lemma_subseq_push_right(t + r, c, data);
            }
        }
        self.paths.at_mut(i).challenges_rcvd = Ghost(c.push(data));
        self.paths.at_mut(i).amp.note(Ghost(AmpEv::Challenged(data)));
        proof {
            lemma_ran_step(a.paths@[i as int]@, self.paths@[i as int]@, AmpEv::Challenged(data));
            Paths::lemma_set(a, *self, i as int);
        }
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-19.17
    //# The recipient of this frame MUST generate a PATH_RESPONSE frame
    //# (Section 19.18) containing the same Data value.
    /// The oldest owed PATH_RESPONSE data on path `id`. Each one is handed out once, and the
    /// handed-out sequence stays a subsequence of the challenges received (`lemma_wf`).
    pub fn take_response(&mut self, id: PathId) -> (r: Option<[u8; 8]>)
        requires
            old(self).wf(),
            old(self).has(id),
        ensures
            final(self).wf(),
            r == if old(self).path(id).responses.len() > 0 {
                Some(old(self).path(id).responses[0])
            } else {
                None
            },
            r matches Some(x) ==> {
                &&& kept(*old(self), *final(self), id)
                &&& final(self).last_validated_spec() == old(self).last_validated_spec()
                &&& final(self).hist_spec() == old(self).hist_spec()
                &&& final(self).path(id) == (SpecPath {
                    responses: old(self).path(id).responses.drop_first(),
                    responses_taken: old(self).path(id).responses_taken.push(x),
                    amp_trace: old(self).path(id).amp_trace.push(AmpEv::Echoed(x)),
                    ..old(self).path(id)
                })
            },
            r is None ==> *final(self) == *old(self),
    {
        proof { reveal(sent_told); }
        let i = self.find(id);
        if self.paths.index(i).responses.len() == 0 {
            return None;
        }
        let ghost a = *self;
        proof {
            assert(path_wf(self.paths@[i as int]));
        }
        let ghost t = self.paths@[i as int].responses_taken@;
        let ghost r0 = self.paths@[i as int].responses@;
        let x = self.paths.at_mut(i).responses.pop_front();
        self.paths.at_mut(i).responses_taken = Ghost(t.push(x));
        self.paths.at_mut(i).amp.note(Ghost(AmpEv::Echoed(x)));
        proof {
            assert(t.push(x) + r0.drop_first() =~= t + r0);
            assert(self.paths@[i as int].responses@ =~= r0.drop_first());
            lemma_ran_step(a.paths@[i as int]@, self.paths@[i as int]@, AmpEv::Echoed(x));
            Paths::lemma_set(a, *self, i as int);
        }
        Some(x)
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.1
    //# The endpoint MUST use unpredictable data in every PATH_CHALLENGE
    //# frame so that it can associate the peer's response with the
    //# corresponding PATH_CHALLENGE.
    /// Start validating path `id` with `data`, drawn from the shell's randomness at `now`. An
    /// earlier challenge on the path is replaced, and kept in `past` if it was sent. A Validated path stays Validated (an MTU probe,
    /// §8.2.1).
    pub fn start_challenge(&mut self, id: PathId, data: [u8; 8], now: u64, Ghost(slice): Ghost<int>)
        requires
            old(self).wf(),
            old(self).has(id),
            old(self).may_ask(id),
            // a challenge that went and whose time runs is not replaced (RFC 9000 §8.2.3)
            timed(old(self).path(id)) ==> expired(old(self).path(id), now),
        ensures
            final(self).wf(),
            kept(*old(self), *final(self), id),
            final(self).last_validated_spec() == old(self).last_validated_spec(),
            final(self).hist_spec() == old(self).hist_spec(),
            forall|q: PathId| #[trigger] final(self).fresh_id(q) == old(self).fresh_id(q),
            final(self).path(id) == (SpecPath {
                challenge: Some(
                    (data, now, false),
                ),
                owed: true,
                state: if old(self).path(id).state is Unvalidated {
                    PathState::Validating
                } else {
                    old(self).path(id).state
                },
                chals: old(self).path(id).chals.push((slice, data@)),
                amp_trace: old(self).path(id).amp_trace.push(AmpEv::Started { data, now }),
                lost: match old(self).path(id).challenge {
                    Some(c) if !old(self).path(id).owed => lost_push(old(self).path(id).past, old(self).path(id).lost),
                    _ => old(self).path(id).lost,
                },
                // a sent one that this replaces is still answered for
                past: match old(self).path(id).challenge {
                    Some(c) if !old(self).path(id).owed => past_push(old(self).path(id).past, (c.0, c.2)),
                    _ => old(self).path(id).past,
                },
                ..old(self).path(id)
            }),
    {
        proof { reveal(sent_told); }
        let i = self.find(id);
        let ghost a = *self;
        proof {
            assert(path_wf(self.paths@[i as int]));
            a.lemma_index(i as int);
            // A path due its second validation was validated by an answer: the handshake's shows 1200 bytes.
            let p = a.paths@[i as int]@;
            if a.mtu_due(id) && !trace_answered(p.amp_trace) {
                crate::api_spec::road::lemma_never_small(p.amp_trace);
                assert(crate::api_spec::path_run::val_of(p) == crate::api_spec::path_run::val_run(p.amp_trace)) by {
                    reveal(crate::api_spec::path_run::path_ran);
                }
                assert(false);
            }
        }
        self.paths.at_mut(i).chals = Ghost(a.path(id).chals.push((slice, data@)));
        if !self.paths.index(i).challenge_owed {
            if let Some((d, _, padded)) = self.paths.index(i).challenge {
                if self.paths.index(i).past.full() && self.paths.index(i).lost > 0 {
                    self.paths.at_mut(i).lost = self.paths.index(i).lost - 1;
                }
                self.paths.at_mut(i).past.push((d, padded));
            }
        }
        self.paths.at_mut(i).challenge = Some((data, now, false));
        self.paths.at_mut(i).challenge_owed = true;
        if let PathState::Unvalidated = self.paths.index(i).state {
            self.paths.at_mut(i).state = PathState::Validating;
        }
        self.paths.at_mut(i).amp.note(Ghost(AmpEv::Started { data, now }));
        proof {
            assert(self.paths@[i as int]@.chals == a.paths@[i as int]@.chals.push((slice, data@)));
            lemma_ran_step(a.paths@[i as int]@, self.paths@[i as int]@, AmpEv::Started { data, now });
            Paths::lemma_set(a, *self, i as int);
            assert forall|q: PathId| #![trigger self.has(q)] #![trigger a.has(q)] self.has(q) == a.has(q) by {
                assert(self.ids() =~= a.ids());
            }
            assert forall|q: PathId| #[trigger] self.fresh_id(q) == a.fresh_id(q) by {
                assert(self.next_id(path_slot(q)) == a.next_id(path_slot(q)));
                assert(slot_free(*self, path_slot(q)) == slot_free(a, path_slot(q)));
            }
        }
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.1
    //# An endpoint MUST expand datagrams that contain a PATH_CHALLENGE frame
    //# to at least the smallest allowed maximum datagram size of 1200 bytes,
    //# unless the anti-amplification limit for the path does not permit
    //# sending a datagram of this size.
    /// The owed challenge's data on path `id`, now being sent; `padded` says whether its
    /// datagram reached 1200 bytes (3d2 pads it). §8.2.4's timer starts here, at the send: one
    /// that started at `start_challenge` could expire before the peer ever saw the challenge. The deadline, three of `pto_us` after `now`, is
    /// kept from here on: round trips that change while the answer is on its way move no end (docs/rca/2026-12-28-a-deadline-that-moved.md).
    pub fn take_challenge(&mut self, id: PathId, padded: bool, now: u64, pto_us: u64) -> (r: Option<[u8; 8]>)
        requires
            old(self).wf(),
            old(self).has(id),
            // §8.2.1: nothing limits what goes to a validated address.
            old(self).path(id).state is Validated ==> padded,
            // A path the handshake validated has room for 1200 bytes (`path_run::ask_fits`).
            crate::api_spec::home_ids::hs_in(old(self).amp_trace(id)) ==> padded,
        ensures
            final(self).wf(),
            r is Some <==> old(self).path(id).owed,
            old(self).path(id).owed ==> {
                &&& old(self).path(id).challenge matches Some((d, _, _))
                &&& r == Some(d)
                &&& kept(*old(self), *final(self), id)
                &&& final(self).last_validated_spec() == old(self).last_validated_spec()
                &&& final(self).hist_spec() == old(self).hist_spec()
                &&& final(self).path(id) == (SpecPath {
                    owed: false,
                    challenge: Some((d, spec_sat_add(now, spec_sat3(pto_us)), padded)),
                    past: past_trim(old(self).path(id).past),
                    lost: lost_trim(old(self).path(id).past, old(self).path(id).lost),
                    sent: past_push(old(self).path(id).sent, (d, padded)),
                    amp_trace: old(self).path(id).amp_trace.push(AmpEv::Asked { data: d, padded, now, pto_us }),
                    ..old(self).path(id)
                })
            },
            !old(self).path(id).owed ==> *final(self) == *old(self),
    {
        proof { reveal(sent_told); }
        let i = self.find(id);
        if !self.paths.index(i).challenge_owed {
            return None;
        }
        let ghost a = *self;
        proof {
            assert(path_wf(self.paths@[i as int]));
        }
        match self.paths.index(i).challenge {
            Some((d, _, _)) => {
                self.paths.at_mut(i).challenge = Some((d, sat_add(now, sat3(pto_us)), padded));
                self.paths.at_mut(i).challenge_owed = false;
                if self.paths.index(i).past.over() && self.paths.index(i).lost > 0 {
                    self.paths.at_mut(i).lost = self.paths.index(i).lost - 1;
                }
                self.paths.at_mut(i).past.trim();
                self.paths.at_mut(i).sent.push((d, padded));
                proof {
                    lemma_ring_push(a.paths@[i as int].sent.view(), asked_data(a.paths@[i as int]@.amp_trace), (d, padded));
                    assert(path_wf(a.paths@[i as int]));
                }
                self.paths.at_mut(i).amp.note(Ghost(AmpEv::Asked { data: d, padded, now, pto_us }));
                proof {
                    lemma_ran_step(a.paths@[i as int]@, self.paths@[i as int]@, AmpEv::Asked { data: d, padded, now, pto_us });
                    Paths::lemma_set(a, *self, i as int);
                }
                Some(d)
            },
            None => None,
        }
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.3
    //# Path validation succeeds when a PATH_RESPONSE frame is received that
    //# contains the data that was sent in a previous PATH_CHALLENGE frame.
    /// A PATH_RESPONSE with `data` arrived, on whatever path: it validates the path whose challenge it can be associated
    /// with (`sole_taker`: the one out, or a kept one, `past`), and that path's MTU when the challenge's datagram
    /// reached 1200 bytes. Data two paths would take is nobody's (§8.2.1).
    #[verifier::spinoff_prover]
    pub fn on_response(&mut self, data: [u8; 8]) -> (r: Option<PathId>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            r matches Some(q) ==> {
                &&& old(self).has(q)
                &&& takes(old(self).path(q), data)
                &&& sole_taker(*old(self), q, data)
                &&& !answers(old(self).path(q), data) ==> forall|q2: PathId| #[trigger] old(self).has(q2) ==> !answers(old(self).path(q2), data)
                &&& kept(*old(self), *final(self), q)
                &&& final(self).hist_spec() == hist_after(old(self).hist_spec(), q, final(self).path(q).mtu_failed)
                &&& final(self).path(q) == (SpecPath {
                    budget: final(self).path(q).budget,
                    ..answered_path(old(self).path(q), data)
                })
            },
            r is None ==> (forall|q: PathId| #[trigger] old(self).has(q) ==> !sole_taker(*old(self), q, data))
                && *final(self) == *old(self),
    {
        // The first two that sent it among their newest.
        let (mut s1, mut s2): (Option<usize>, bool) = (None, false);
        let mut i: usize = 0;
        while i < self.paths.len()
            invariant
                self.wf(),
                *self == *old(self),
                i <= self.paths@.len(),
                s1 matches Some(a) ==> a < i && recent(self.paths@[a as int]@, data),
                s1 is None ==> !s2 && forall|k: int| 0 <= k < i ==> !recent(#[trigger] self.paths@[k]@, data),
                !s2 ==> forall|k: int| 0 <= k < i && s1 != Some(k as usize) ==> !recent(#[trigger] self.paths@[k]@, data),
                s2 ==> exists|k: int| 0 <= k < i && s1 != Some(k as usize) && recent(#[trigger] self.paths@[k]@, data),
            decreases self.paths@.len() - i,
        {
            let (sent, _) = self.claim(i, data);
            if sent {
                if s1.is_none() {
                    s1 = Some(i);
                } else {
                    s2 = true;
                    assert(recent(self.paths@[i as int]@, data));
                }
            }
            i += 1;
        }
        let pick = if s2 {
            None
        } else {
            match s1 {
                Some(a) => match self.claim(a, data).1 {
                    Some(wide) => Some((a, wide)),
                    None => None,
                },
                None => None,
            }
        };
        proof {
            self.lemma_pick(data, s1, s2, pick);
        }
        match pick {
            Some((a, wide)) => {
                proof {
                    assert(self.paths@[a as int]@ == self.path(self.paths@[a as int].id)) by {
                        self.lemma_index(a as int);
                    }
                    assert forall|q2: PathId| !answers(self.paths@[a as int]@, data) && #[trigger] self.has(q2) implies !answers(self.path(q2), data) by {
                        if answers(self.path(q2), data) {
                            let k = self.lemma_has(q2);
                            assert(path_wf(self.paths@[k]));
                            lemma_answers_recent(self.path(q2), data);
                        }
                    }
                }
                Some(self.answer_at(a, data, wide))
            },
            None => None,
        }
    }

    /// Whether entry `i` sent `data` among its newest, and whether it takes it: then with its kept challenge's `wide`, for when
    /// none out has the data.
    #[verifier::spinoff_prover]
    fn claim(&self, i: usize, data: [u8; 8]) -> (r: (bool, Option<bool>))
        requires
            self.wf(),
            i < self.paths@.len(),
        ensures
            r.0 == recent(self.paths@[i as int]@, data),
            r.1 is Some <==> takes(self.paths@[i as int]@, data),
            r.1 is Some && !answers(self.paths@[i as int]@, data) ==> r.1.unwrap() == past_wide(self.paths@[i as int]@.past, data),
    {
        proof {
            assert(path_wf(self.paths@[i as int]));
        }
        let sent = self.paths.index(i).sent.find(data).is_some();
        let cur = !self.paths.index(i).challenge_owed && match self.paths.index(i).challenge {
            Some((d, _, _)) => {
                let eq = d == data;
                proof {
                    if eq {
                        assert(d =~= data);
                    }
                }
                eq
            },
            None => false,
        };
        let past = self.paths.index(i).past.find(data);
        proof {
            assert(cur == answers(self.paths@[i as int]@, data));
        }
        let take = match past {
            Some(w) => Some(w),
            None => if cur {
                Some(false)
            } else {
                None
            },
        };
        (sent, take)
    }

    /// `on_response`'s choice is the sole taker, if there is one (split from it for the rlimit).
    proof fn lemma_pick(&self, data: [u8; 8], s1: Option<usize>, s2: bool, pick: Option<(usize, bool)>)
        requires
            self.wf(),
            s1 matches Some(a) ==> a < self.paths@.len() && recent(self.paths@[a as int]@, data),
            s1 is None ==> !s2 && forall|k: int| 0 <= k < self.paths@.len() ==> !recent(#[trigger] self.paths@[k]@, data),
            !s2 ==> forall|k: int| 0 <= k < self.paths@.len() && s1 != Some(k as usize) ==> !recent(#[trigger] self.paths@[k]@, data),
            s2 ==> exists|k: int| 0 <= k < self.paths@.len() && s1 != Some(k as usize) && recent(#[trigger] self.paths@[k]@, data),
            s2 || s1 is None ==> pick is None,
            !s2 && s1 is Some ==> (pick is Some <==> takes(self.paths@[s1.unwrap() as int]@, data)),
            !s2 && s1 is Some && pick is Some ==> pick.unwrap().0 == s1.unwrap() && (!answers(self.paths@[s1.unwrap() as int]@, data)
                ==> pick.unwrap().1 == past_wide(self.paths@[s1.unwrap() as int]@.past, data)),
        ensures
            pick matches Some(a) ==> a.0 < self.paths@.len() && takes(self.paths@[a.0 as int]@, data) && recent(self.paths@[a.0 as int]@, data)
                && sole_taker(*self, self.paths@[a.0 as int].id, data)
                && (!answers(self.paths@[a.0 as int]@, data) ==> a.1 == past_wide(self.paths@[a.0 as int]@.past, data)),
            pick is None ==> forall|q: PathId| #[trigger] self.has(q) ==> !sole_taker(*self, q, data),
    {
        if let Some(a) = pick {
            let k = a.0 as int;
            assert(s1 is Some && a.0 == s1.unwrap() && !s2);
            let q = self.paths@[k].id;
            self.lemma_index(k);
            assert(!sent_elsewhere(*self, q, data)) by {
                if sent_elsewhere(*self, q, data) {
                    let r = choose|r: PathId| r != q && #[trigger] self.has(r) && recent(self.path(r), data);
                    let j = self.lemma_has(r);
                    assert(recent(self.paths@[j]@, data));
                }
            }
        } else {
            assert forall|q: PathId| #[trigger] self.has(q) implies !sole_taker(*self, q, data) by {
                let k = self.lemma_has(q);
                if sole_taker(*self, q, data) {
                    assert(takes(self.paths@[k]@, data) && recent(self.paths@[k]@, data));
                    let w = if s2 {
                        choose|w: int| 0 <= w < self.paths@.len() && s1 != Some(w as usize) && recent(#[trigger] self.paths@[w]@, data)
                    } else {
                        s1.unwrap() as int
                    };
                    let w2 = if w != k { w } else { s1.unwrap() as int };
                    if w2 != k {
                        self.lemma_index(w2);
                        assert(self.has(self.paths@[w2].id));
                        assert(sent_elsewhere(*self, q, data));
                    }
                }
            }
        }
    }

    /// `answer_at`'s writes to entry `i` (split for the rlimit): `answered_path`, the history aside.
    #[verifier::spinoff_prover]
    fn set_answered(&mut self, i: usize, data: [u8; 8], cur: bool, wide: bool, failed: bool, older: bool)
        requires
            old(self).paths.wf(),
            i < old(self).paths@.len(),
            path_wf(old(self).paths@[i as int]),
            takes(old(self).paths@[i as int]@, data),
            recent(old(self).paths@[i as int]@, data),
            cur == answers(old(self).paths@[i as int]@, data),
            wide == (old(self).paths@[i as int]@.mtu_ok || (cur && old(self).paths@[i as int]@.challenge.unwrap().2)
                || past_wide(old(self).paths@[i as int]@.past, data)),
            older == shadowed(old(self).paths@[i as int]@, data),
            failed == (!cur && !wide && (old(self).paths@[i as int]@.mtu_failed || older)),
        ensures
            final(self).paths.wf(),
            final(self).paths@.len() == old(self).paths@.len(),
            final(self).paths.cap() == old(self).paths.cap(),
            forall|k: int| 0 <= k < old(self).paths@.len() && k != i ==> final(self).paths@[k] == old(self).paths@[k],
            final(self).paths@[i as int].id == old(self).paths@[i as int].id,
            path_wf(final(self).paths@[i as int]),
            final(self).paths@[i as int]@ == (SpecPath {
                budget: final(self).paths@[i as int]@.budget,
                ..answered_path(old(self).paths@[i as int]@, data)
            }),
            final(self).active == old(self).active,
            final(self).retired == old(self).retired,
            final(self).next == old(self).next,
            final(self).hist == old(self).hist,
            final(self).nh == old(self).nh,
            final(self).names == old(self).names,
            final(self).nn == old(self).nn,
    {
        proof { reveal(sent_told); }
        proof {
            assert(path_wf(self.paths@[i as int]));
        }
        if cur {
            self.paths.at_mut(i).challenge = None;
        } else if !wide && !self.paths.index(i).challenge_owed {
            if let Some((d, _, padded)) = self.paths.index(i).challenge {
                if !padded {
                    if self.paths.index(i).past.full() && self.paths.index(i).lost > 0 {
                        self.paths.at_mut(i).lost = self.paths.index(i).lost - 1;
                    }
                    self.paths.at_mut(i).past.push((d, false));
                    self.paths.at_mut(i).challenge = None;
                }
            }
        }
        self.paths.at_mut(i).amp.answered(Ghost(data));
        self.paths.at_mut(i).state = PathState::Validated;
        self.paths.at_mut(i).mtu_ok = wide;
        self.paths.at_mut(i).mtu_failed = failed;
        if !older {
            self.paths.at_mut(i).lost = 0;
        }
        proof {
            let t = old(self).paths@[i as int].amp.trace();
            assert(t.push(AmpEv::Answered(data)).drop_last() =~= t);
            lemma_recent_newest(old(self).paths@[i as int]@, data);
            lemma_ran_step(old(self).paths@[i as int]@, self.paths@[i as int]@, AmpEv::Answered(data));
        }
    }

    /// Entry `i`, which takes `data`, is answered; `wide` is its kept challenge's, when none out has the data.
    #[verifier::spinoff_prover]
    fn answer_at(&mut self, i: usize, data: [u8; 8], wide: bool) -> (q: PathId)
        requires
            old(self).wf(),
            i < old(self).paths@.len(),
            takes(old(self).paths@[i as int]@, data),
            recent(old(self).paths@[i as int]@, data),
            !answers(old(self).paths@[i as int]@, data) ==> wide == past_wide(old(self).paths@[i as int]@.past, data),
        ensures
            final(self).wf(),
            q == old(self).paths@[i as int].id,
            old(self).has(q),
            old(self).path(q) == old(self).paths@[i as int]@,
            kept(*old(self), *final(self), q),
            final(self).hist_spec() == hist_after(old(self).hist_spec(), q, final(self).path(q).mtu_failed),
            final(self).path(q) == (SpecPath {
                budget: final(self).path(q).budget,
                ..answered_path(old(self).path(q), data)
            }),
    {
        let id = self.paths.index(i).id;
        let ghost a = *self;
        proof {
            assert(path_wf(self.paths@[i as int]));
            a.lemma_index(i as int);
            assert(a.hist_spec().contains(id) <==> a.has(id) && usable(a.path(id)));
        }
        let cur = !self.paths.index(i).challenge_owed && match self.paths.index(i).challenge {
            Some((d, _, _)) => {
                let eq = d == data;
                proof {
                    if eq {
                        assert(d =~= data);
                    }
                }
                eq
            },
            None => false,
        };
        // A kept challenge may have the data of the one out: either going in 1200 bytes says the path carries them.
        let wide = self.paths.index(i).mtu_ok || if cur {
            (match self.paths.index(i).challenge {
                Some((_, _, padded)) => padded,
                None => false,
            }) || match self.paths.index(i).past.find(data) {
                Some(w) => w,
                None => {
                    proof {
                        assert(!past_wide(self.paths@[i as int]@.past, data));
                    }
                    false
                },
            }
        } else {
            wide
        };
        let older = !cur && !matches!(self.paths.index(i).state, PathState::Validated) && self.paths.index(i).past.older(
            data,
            self.paths.index(i).lost,
        );
        let failed = !cur && !wide && (self.paths.index(i).mtu_failed || older);
        // A failed one is not in the history.
        if !failed {
            self.note_validated(id);
        }
        self.set_answered(i, data, cur, wide, failed, older);
        proof {
            Paths::lemma_set(a, *self, i as int);
        }
        id
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.1
    //# To ensure that the path MTU is large enough, the endpoint
    //# MUST perform a second path validation by sending a PATH_CHALLENGE
    //# frame in a datagram of at least 1200 bytes.
    //= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.3
    //# However, the endpoint MUST initiate
    //# another path validation with an expanded datagram to verify that the
    //# path supports the required MTU.
    /// Path `id` is validated but its MTU is not, and no challenge is underway: 3d2 starts a
    /// second validation, sent in a datagram of at least 1200 bytes.
    pub fn needs_mtu_probe(&self, id: PathId) -> (r: bool)
        requires
            self.wf(),
            self.has(id),
        ensures
            r == self.mtu_due(id),
    {
        let i = self.find(id);
        match self.paths.index(i).state {
            PathState::Validated => !self.paths.index(i).mtu_ok && self.paths.index(i).challenge.is_none(),
            _ => false,
        }
    }

    /// `abandon_at`: path `i`'s challenge given up and its state settled (split for the rlimit).
    #[verifier::spinoff_prover]
    proof fn lemma_abandoned(a: Paths, b: Paths, i: int, e: AmpEv)
        requires
            a.wf(),
            0 <= i < a.paths@.len(),
            b.paths.wf() && b.paths.cap() == a.paths.cap(),
            timed(a.paths@[i]@),
            e is Expired,
            b.paths@.len() == a.paths@.len(),
            forall|k: int| 0 <= k < a.paths@.len() && k != i ==> b.paths@[k] == a.paths@[k],
            b.paths@[i].id == a.paths@[i].id,
            b.paths@[i]@ == (SpecPath {
                challenge: None,
                lost: lost_after(a.paths@[i]@),
                past: past_push(a.paths@[i]@.past, (a.paths@[i]@.challenge.unwrap().0, a.paths@[i]@.challenge.unwrap().2)),
                state: if a.paths@[i]@.state is Validated {
                    PathState::Validated
                } else {
                    PathState::Unvalidated
                },
                mtu_failed: a.paths@[i]@.mtu_failed || mtu_fail(a.paths@[i]@),
                amp_trace: a.paths@[i]@.amp_trace.push(e),
                ..a.paths@[i]@
            }),
            path_wf(b.paths@[i]),
            b.active == a.active,
            b.names == a.names,
            b.nn == a.nn,
            b.retired == a.retired,
            b.next == a.next,
            b.nh <= MAX_PATHS,
            b.hist_spec() == if mtu_fail(a.paths@[i]@) {
                hist_drop(a.hist_spec(), a.paths@[i].id)
            } else {
                a.hist_spec()
            },
        ensures
            b.wf(),
            kept(a, b, a.paths@[i].id),
            b.last_validated_spec() == if mtu_fail(a.path(a.paths@[i].id))
                && a.last_validated_spec() == Some(a.paths@[i].id) {
                a.prev_validated_spec()
            } else {
                a.last_validated_spec()
            },
            b.hist_spec() == if mtu_fail(a.path(a.paths@[i].id)) {
                hist_drop(a.hist_spec(), a.paths@[i].id)
            } else {
                a.hist_spec()
            },
            b.path(a.paths@[i].id) == (SpecPath {
                challenge: None,
                lost: lost_after(a.path(a.paths@[i].id)),
                past: past_push(a.path(a.paths@[i].id).past, (a.path(a.paths@[i].id).challenge.unwrap().0, a.path(a.paths@[i].id).challenge.unwrap().2)),
                state: if a.path(a.paths@[i].id).state is Validated {
                    PathState::Validated
                } else {
                    PathState::Unvalidated
                },
                mtu_failed: a.path(a.paths@[i].id).mtu_failed || mtu_fail(a.path(a.paths@[i].id)),
                amp_trace: a.path(a.paths@[i].id).amp_trace.push(e),
                ..a.path(a.paths@[i].id)
            }),
            b.timed_count() < a.timed_count(),
    {
        Paths::lemma_set(a, b, i);
        lemma_tcount_update(a.paths@, i, b.paths@[i]);
        assert(b.paths@ =~= a.paths@.update(i, b.paths@[i]));
    }

    /// `on_timeout`'s abandon step: entry `i` is the lowest expired one; its challenge is
    /// cleared (split from `on_timeout` for the rlimit).
    #[verifier::spinoff_prover]
    fn abandon_at(&mut self, i: usize, Ghost(now): Ghost<u64>, Ghost(pto_us): Ghost<u64>) -> (q: PathId)
        requires
            old(self).wf(),
            i < old(self).paths@.len(),
            expired(old(self).paths@[i as int]@, now),
            forall|k: int| 0 <= k < i ==> !expired(#[trigger] old(self).paths@[k]@, now),
        ensures
            final(self).wf(),
            old(self).has(q),
            expired(old(self).path(q), now),
            forall|q2: PathId|
                #[trigger] old(self).has(q2) && old(self).index_spec(q2).unwrap()
                    < old(self).index_spec(q).unwrap() ==> !expired(
                    old(self).path(q2),
                    now),
            kept(*old(self), *final(self), q),
            final(self).last_validated_spec() == if mtu_fail(old(self).path(q))
                && old(self).last_validated_spec() == Some(q) {
                old(self).prev_validated_spec()
            } else {
                old(self).last_validated_spec()
            },
            final(self).hist_spec() == if mtu_fail(old(self).path(q)) {
                hist_drop(old(self).hist_spec(), q)
            } else {
                old(self).hist_spec()
            },
            final(self).path(q) == (SpecPath {
                challenge: None,
                lost: lost_after(old(self).path(q)),
                past: past_push(old(self).path(q).past, (old(self).path(q).challenge.unwrap().0, old(self).path(q).challenge.unwrap().2)),
                state: if old(self).path(q).state is Validated {
                    PathState::Validated
                } else {
                    PathState::Unvalidated
                },
                mtu_failed: old(self).path(q).mtu_failed || mtu_fail(old(self).path(q)),
                amp_trace: old(self).path(q).amp_trace.push(AmpEv::Expired { now, pto_us }),
                ..old(self).path(q)
            }),
            final(self).timed_count() < old(self).timed_count(),
    {
        proof { reveal(sent_told); }
        let id = self.paths.index(i).id;
        let ghost a = *self;
        proof {
            assert(path_wf(self.paths@[i as int]));
            Paths::lemma_lowest_expired(a, i as int, now, pto_us);
        }
        self.paths.at_mut(i).give_up_challenge();
        match self.paths.index(i).state {
            PathState::Validated => {
                if !self.paths.index(i).mtu_ok {
                    self.paths.at_mut(i).mtu_failed = true;
                    self.forget_validated(id);
                }
            },
            _ => {
                self.paths.at_mut(i).state = PathState::Unvalidated;
            },
        }
        self.paths.at_mut(i).amp.note(Ghost(AmpEv::Expired { now, pto_us }));
        proof {
            lemma_ran_step(a.paths@[i as int]@, self.paths@[i as int]@, AmpEv::Expired { now, pto_us });
            Paths::lemma_abandoned(a, *self, i as int, AmpEv::Expired { now, pto_us });
        }
        id
    }

    /// Entry `i` is expired and no lower entry is: no path below it in the table is expired.
    proof fn lemma_lowest_expired(a: Paths, i: int, now: u64, pto_us: u64)
        requires
            a.wf(),
            0 <= i < a.paths@.len(),
            expired(a.paths@[i]@, now),
            forall|k: int| 0 <= k < i ==> !expired(#[trigger] a.paths@[k]@, now),
        ensures
            a.has(a.paths@[i].id),
            a.index_spec(a.paths@[i].id) == Some(i as usize),
            a.path(a.paths@[i].id) == a.paths@[i]@,
            expired(a.path(a.paths@[i].id), now),
            forall|q2: PathId|
                #[trigger] a.has(q2) && a.index_spec(q2).unwrap() < a.index_spec(
                    a.paths@[i].id,
                ).unwrap() ==> !expired(a.path(q2), now),
    {
        a.lemma_index(i);
        assert forall|q2: PathId|
            #[trigger] a.has(q2) && a.index_spec(q2).unwrap() < a.index_spec(
                a.paths@[i].id,
            ).unwrap() implies !expired(a.path(q2), now) by {
            let j = a.lemma_has(q2);
            assert(!expired(a.paths@[j]@, now));
        }
    }

    /// Abandon at most one expired validation (§8.2.4: 3·PTO after the challenge started):
    /// the lowest entry whose sent challenge has expired. Its challenge is cleared and it is
    /// Unvalidated again, unless it was Validated. A Validated path without a confirmed MTU
    /// failed its MTU probe: it is marked `mtu_failed` and leaves the validation history, so
    /// `last_validated` names the most recently validated path still usable (§9.3.2), or None when there is none.
    pub fn on_timeout(&mut self, now: u64, pto_us: u64) -> (failed: Option<PathId>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            failed matches Some(q) ==> {
                &&& old(self).has(q)
                &&& expired(old(self).path(q), now)
                &&& forall|q2: PathId|
                    #[trigger] old(self).has(q2) && old(self).index_spec(q2).unwrap()
                        < old(self).index_spec(q).unwrap() ==> !expired(
                        old(self).path(q2),
                        now)
                &&& kept(*old(self), *final(self), q)
                &&& final(self).last_validated_spec() == if mtu_fail(old(self).path(q))
                    && old(self).last_validated_spec() == Some(q) {
                    old(self).prev_validated_spec()
                } else {
                    old(self).last_validated_spec()
                }
                &&& final(self).hist_spec() == if mtu_fail(old(self).path(q)) {
                    hist_drop(old(self).hist_spec(), q)
                } else {
                    old(self).hist_spec()
                }
                &&& final(self).path(q) == (SpecPath {
                    challenge: None,
                    lost: lost_after(old(self).path(q)),
                    past: past_push(old(self).path(q).past, (old(self).path(q).challenge.unwrap().0, old(self).path(q).challenge.unwrap().2)),
                    state: if old(self).path(q).state is Validated {
                        PathState::Validated
                    } else {
                        PathState::Unvalidated
                    },
                    mtu_failed: old(self).path(q).mtu_failed || mtu_fail(old(self).path(q)),
                    amp_trace: old(self).path(q).amp_trace.push(AmpEv::Expired { now, pto_us }),
                    ..old(self).path(q)
                })
                &&& final(self).timed_count() < old(self).timed_count()
            },
            failed is None ==> (forall|q: PathId| #[trigger] old(self).has(q) ==> !expired(
                old(self).path(q),
                now)) && *final(self) == *old(self),
    {
        let mut i: usize = 0;
        while i < self.paths.len()
            invariant
                self.wf(),
                *self == *old(self),
                i <= self.paths@.len(),
                forall|k: int| 0 <= k < i ==> !expired(#[trigger] self.paths@[k]@, now),
            decreases self.paths@.len() - i,
        {
            if !self.paths.index(i).challenge_owed {
                if let Some((_, end, _)) = self.paths.index(i).challenge {
                    if now >= end {
                        return Some(self.abandon_at(i, Ghost(now), Ghost(pto_us)));
                    }
                }
            }
            i += 1;
        }
        proof {
            assert forall|q: PathId| #[trigger] self.has(q) implies !expired(
                self.path(q),
                now) by {
                let j = self.lemma_has(q);
                assert(!expired(self.paths@[j]@, now));
            }
        }
        None
    }

    /// The earliest time `on_timeout` abandons a validation; None when no sent challenge is
    /// waiting.
    pub fn deadline(&self) -> (r: Option<u64>)
        requires
            self.wf(),
        ensures
            r is None <==> forall|q: PathId| #[trigger] self.has(q) ==> !timed(self.path(q)),
            r matches Some(d) ==> {
                &&& exists|q: PathId|
                    #[trigger] self.has(q) && timed(self.path(q)) && d == expiry(
                        self.path(q))
                &&& forall|q: PathId|
                    #[trigger] self.has(q) && timed(self.path(q)) ==> d <= expiry(
                        self.path(q))
            },
    {
        let mut best: Option<u64> = None;
        let mut i: usize = 0;
        while i < self.paths.len()
            invariant
                self.wf(),
                i <= self.paths@.len(),
                best is None <==> forall|k: int| 0 <= k < i ==> !timed(#[trigger] self.paths@[k]@),
                best matches Some(d) ==> {
                    &&& exists|k: int|
                        0 <= k < i && timed(#[trigger] self.paths@[k]@) && d == expiry(
                            self.paths@[k]@)
                    &&& forall|k: int|
                        0 <= k < i && timed(#[trigger] self.paths@[k]@) ==> d <= expiry(
                            self.paths@[k]@)
                },
            decreases self.paths@.len() - i,
        {
            if !self.paths.index(i).challenge_owed {
                if let Some((_, e, _)) = self.paths.index(i).challenge {
                    best = match best {
                        Some(d) if d <= e => Some(d),
                        _ => Some(e),
                    };
                }
            }
            i += 1;
        }
        proof {
            assert forall|q: PathId| #[trigger] self.has(q) && timed(self.path(q)) implies best is Some
                && best.unwrap() <= expiry(self.path(q)) by {
                let j = self.lemma_has(q);
                assert(timed(self.paths@[j]@));
            }
            if let Some(d) = best {
                let k = choose|k: int|
                    0 <= k < self.paths@.len() && timed(#[trigger] self.paths@[k]@) && d == expiry(
                        self.paths@[k]@);
                self.lemma_index(k);
                assert(self.has(self.paths@[k].id));
            } else {
                assert forall|q: PathId| #[trigger] self.has(q) implies !timed(self.path(q)) by {
                    let j = self.lemma_has(q);
                }
            }
        }
        best
    }

    pub fn active(&self) -> (r: PathId)
        ensures
            r == self.active_spec(),
    {
        self.active
    }

    /// Send on path `id` from now on.
    pub fn set_active(&mut self, id: PathId)
        requires
            old(self).wf(),
            old(self).has(id),
        ensures
            final(self).wf(),
            final(self).active_spec() == id,
            final(self).ids() == old(self).ids(),
            final(self).timed_count() == old(self).timed_count(),
            final(self).retired_spec() == old(self).retired_spec(),
            final(self).last_validated_spec() == old(self).last_validated_spec(),
            final(self).hist_spec() == old(self).hist_spec(),
            forall|q: PathId| #[trigger] final(self).path(q) == old(self).path(q),
    {
        self.active = id;
        proof {
            Paths::lemma_retired_same(*old(self), *self);
            Paths::lemma_heard_same(*old(self), *self);
        }
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-9.3.2
    //# To protect the connection from failing due to such a spurious
    //# migration, an endpoint MUST revert to using the last validated peer
    //# address when validation of a new peer address fails.
    /// The peer's newest packet came from path `id`: send there from now on, and, if it is usable, revert to it, not to one that was validated
    /// since and that the peer has left.
    pub fn follow(&mut self, id: PathId)
        requires
            old(self).wf(),
            old(self).has(id),
        ensures
            final(self).wf(),
            final(self).active_spec() == id,
            final(self).ids() == old(self).ids(),
            final(self).timed_count() == old(self).timed_count(),
            final(self).retired_spec() == old(self).retired_spec(),
            final(self).hist_spec() == if usable(old(self).path(id)) {
                hist_note(old(self).hist_spec(), id)
            } else {
                old(self).hist_spec()
            },
            usable(old(self).path(id)) ==> final(self).last_validated_spec() == Some(id),
            forall|q: PathId| #[trigger] final(self).path(q) == old(self).path(q),
    {
        let i = self.find(id);
        let ghost a = *self;
        if matches!(self.paths.index(i).state, PathState::Validated) && !self.paths.index(i).mtu_failed {
            self.note_validated(id);
            proof {
                assert(path_wf(a.paths@[i as int]));
                Paths::lemma_set(a, *self, i as int);
            }
        }
        self.set_active(id);
    }

    pub fn last_validated(&self) -> (r: Option<PathId>)
        ensures
            r == self.last_validated_spec(),
    {
        if self.nh == 0 || self.nh > MAX_PATHS {
            None
        } else {
            Some(self.hist[self.nh - 1])
        }
    }

    pub fn state(&self, id: PathId) -> (r: PathState)
        requires
            self.wf(),
            self.has(id),
        ensures
            r == self.state_spec(id),
    {
        let i = self.find(id);
        self.paths.index(i).state
    }

    pub fn dcid(&self, id: PathId) -> (r: Option<&[u8]>)
        requires
            self.wf(),
            self.has(id),
        ensures
            opt_slice_view(r) == self.path(id).dcid,
    {
        let i = self.find(id);
        match &self.paths.index(i).dcid {
            Some(v) => Some(v.as_slice()),
            None => None,
        }
    }

    /// Set (or, with None, clear) the peer CID used on path `id`; `rec`: the path's history takes it.
    pub fn set_dcid(&mut self, id: PathId, d: Option<&[u8]>, Ghost(rec): Ghost<bool>)
        requires
            old(self).wf(),
            old(self).has(id),
            d matches Some(c) ==> c@.len() <= MAX_CID_LEN,
        ensures
            final(self).wf(),
            kept(*old(self), *final(self), id),
            final(self).last_validated_spec() == old(self).last_validated_spec(),
            final(self).hist_spec() == old(self).hist_spec(),
            final(self).path(id) == dcid_set(old(self).path(id), opt_slice_view(d), rec),
    {
        proof { reveal(sent_told); }
        let i = self.find(id);
        let ghost a = *self;
        proof {
            assert(path_wf(self.paths@[i as int]));
        }
        self.paths.at_mut(i).dcid = match d {
            Some(c) => Some(exact_copy(c)),
            None => None,
        };
        self.paths.at_mut(i).dcids = Ghost(dcid_set(a.path(id), opt_slice_view(d), rec).dcids);
        self.paths.at_mut(i).lone = false;
        proof {
            lemma_ran_same(a.paths@[i as int]@, self.paths@[i as int]@);
            Paths::lemma_set(a, *self, i as int);
        }
    }

    /// Whether no other path was ever given `id`'s DCID.
    pub fn lone(&self, id: PathId) -> (r: bool)
        requires
            self.wf(),
            self.has(id),
        ensures
            r == self.path(id).lone,
    {
        let i = self.find(id);
        self.paths.index(i).lone
    }

    /// Path `id`'s DCID is its own alone (`lone`), or may be another's too.
    pub fn set_lone(&mut self, id: PathId, lone: bool)
        requires
            old(self).wf(),
            old(self).has(id),
        ensures
            final(self).wf(),
            kept(*old(self), *final(self), id),
            final(self).last_validated_spec() == old(self).last_validated_spec(),
            final(self).hist_spec() == old(self).hist_spec(),
            final(self).path(id) == (SpecPath { lone, ..old(self).path(id) }),
    {
        let i = self.find(id);
        let ghost a = *self;
        proof {
            assert(path_wf(self.paths@[i as int]));
        }
        self.paths.at_mut(i).lone = lone;
        proof {
            lemma_ran_same(a.paths@[i as int]@, self.paths@[i as int]@);
            reveal(sent_told);
            Paths::lemma_set(a, *self, i as int);
        }
    }

    /// Every path that sends with `c` stops being `lone`: `c` is about to be another path's too.
    pub fn unlone(&mut self, c: &[u8])
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).ids() == old(self).ids(),
            final(self).active_spec() == old(self).active_spec(),
            final(self).retired_spec() == old(self).retired_spec(),
            final(self).last_validated_spec() == old(self).last_validated_spec(),
            final(self).hist_spec() == old(self).hist_spec(),
            forall|q: PathId| lone_off(old(self).path(q), #[trigger] final(self).path(q)),
            forall|q: PathId| #[trigger] final(self).has(q) && final(self).path(q).dcid == Some(c@) ==> !final(self).path(q).lone,
    {
        let ghost s0 = *self;
        let mut i: usize = 0;
        while i < self.paths.len()
            invariant
                s0 == *old(self),
                self.wf(),
                i <= self.paths@.len(),
                self.ids() == s0.ids(),
                self.active_spec() == s0.active_spec(),
                self.retired_spec() == s0.retired_spec(),
                self.last_validated_spec() == s0.last_validated_spec(),
                self.hist_spec() == s0.hist_spec(),
                forall|q: PathId| lone_off(s0.path(q), #[trigger] self.path(q)),
                forall|k: int| 0 <= k < i ==> ((#[trigger] self.paths@[k])@.dcid == Some(c@) ==> !self.paths@[k]@.lone),
            decreases self.paths@.len() - i,
        {
            let same = match &self.paths.index(i).dcid {
                Some(d) => crate::cid::eq_bytes(d.as_slice(), c),
                None => false,
            };
            if same {
                let ghost a = *self;
                proof {
                    assert(path_wf(self.paths@[i as int]));
                }
                self.paths.at_mut(i).lone = false;
                proof {
                    lemma_ran_same(a.paths@[i as int]@, self.paths@[i as int]@);
            reveal(sent_told);
                    Paths::lemma_set(a, *self, i as int);
                    assert(self.ids() =~= a.ids());
                    assert forall|q: PathId| lone_off(s0.path(q), #[trigger] self.path(q)) by {
                        assert(lone_off(s0.path(q), a.path(q)));
                    }
                }
            }
            i += 1;
        }
        proof {
            assert forall|q: PathId| #[trigger] self.has(q) && self.path(q).dcid == Some(c@) implies !self.path(q).lone by {
                let j = self.lemma_has(q);
                self.lemma_index(j);
            }
        }
    }

    /// `q` is `lone` and may part from the ID it sends with, which other paths hold too: they are all `lone`, and one of them, the
    /// one returned, is `proven` if `q` is and was heard with a CID of ours that every other one of them was heard with.
    #[verifier::spinoff_prover]
    pub fn lone_center(&self, q: PathId) -> (r: Option<PathId>)
        requires
            self.wf(),
            self.has(q),
        ensures
            r matches Some(p) ==> {
                &&& self.path(q).lone && self.path(q).dcid is Some && self.path(q).dcid->0.len() > 0
                &&& p != q && self.has(p) && self.path(p).dcid == self.path(q).dcid
                &&& proven(self.path(q)) ==> proven(self.path(p))
                &&& forall|o: PathId| #[trigger] self.has(o) && o != q && self.path(o).dcid == self.path(q).dcid ==> self.path(o).lone
                    && (o == p || crate::api_spec::cid_hist::cid_rebound(*self, o, p))
            },
    {
        let k = self.find(q);
        if !self.paths.index(k).lone {
            return None;
        }
        let c = match &self.paths.index(k).dcid {
            Some(c) => c.as_slice(),
            None => return None,
        };
        if c.len() == 0 {
            return None;
        }
        proof {
            self.lemma_index(k as int);
        }
        let mut found: Option<usize> = None;
        let mut sure = false;
        let mut i: usize = 0;
        while i < self.paths.len()
            invariant
                self.wf(),
                k < self.paths@.len(),
                i <= self.paths@.len(),
                self.path(q).dcid == Some(c@),
                found matches Some(f) ==> f < self.paths@.len() && f != k && self.paths@[f as int]@.dcid == Some(c@)
                    && (sure ==> proven(self.paths@[f as int]@)),
                !sure ==> forall|j: int| 0 <= j < i && j != k && (#[trigger] self.paths@[j])@.dcid == Some(c@) ==> !proven(self.paths@[j]@),
                sure ==> found is Some,
            decreases self.paths@.len() - i,
        {
            if i != k && !sure {
                let t = self.paths.index(i);
                let same = match &t.dcid {
                    Some(d) => crate::cid::eq_bytes(d.as_slice(), c),
                    None => false,
                };
                if same {
                    found = Some(i);
                    sure = matches!(t.state, PathState::Validated) && t.mtu_ok;
                }
            }
            i += 1;
        }
        let f = match found {
            Some(f) => f,
            None => return None,
        };
        if !sure && matches!(self.paths.index(k).state, PathState::Validated) && self.paths.index(k).mtu_ok {
            return None;
        }
        let p = self.paths.index(f).id;
        proof {
            self.lemma_index(f as int);
            self.lemma_index(k as int);
            assert(self.has(p) && self.path(p) == self.paths@[f as int]@);
        }
        let mut i: usize = 0;
        while i < self.paths.len()
            invariant
                self.wf(),
                k < self.paths@.len(),
                f < self.paths@.len(),
                i <= self.paths@.len(),
                self.paths@[k as int].id == q,
                self.has(p),
                self.path(q).dcid == Some(c@),
                forall|j: int| 0 <= j < i && j != k && (#[trigger] self.paths@[j])@.dcid == Some(c@) ==> self.paths@[j]@.lone && (self.paths@[j].id == p
                    || crate::api_spec::cid_hist::cid_rebound(*self, self.paths@[j].id, p)),
            decreases self.paths@.len() - i,
        {
            if i != k {
                let t = self.paths.index(i);
                let same = match &t.dcid {
                    Some(d) => crate::cid::eq_bytes(d.as_slice(), c),
                    None => false,
                };
                if same {
                    if !t.lone {
                        return None;
                    }
                    if t.id != p {
                        proof {
                            self.lemma_index(i as int);
                        }
                        if !self.heard_both(t.id, p) {
                            return None;
                        }
                        proof {
                            self.lemma_heard_rebound(t.id, p);
                        }
                    }
                }
            }
            i += 1;
        }
        proof {
            assert(p != q) by {
                self.lemma_index(k as int);
                self.lemma_index(f as int);
            }
            assert forall|o: PathId| #[trigger] self.has(o) && o != q && self.path(o).dcid == self.path(q).dcid implies self.path(o).lone && (o == p
                || crate::api_spec::cid_hist::cid_rebound(*self, o, p)) by {
                let j = self.lemma_has(o);
                self.lemma_index(j);
            }
        }
        Some(p)
    }

    /// Path `id` gives up its DCID; `drop`: as if never given it, for no datagram went under it there.
    pub fn forget_dcid(&mut self, id: PathId, Ghost(drop): Ghost<bool>)
        requires
            old(self).wf(),
            old(self).has(id),
        ensures
            final(self).wf(),
            kept(*old(self), *final(self), id),
            final(self).last_validated_spec() == old(self).last_validated_spec(),
            final(self).hist_spec() == old(self).hist_spec(),
            final(self).path(id) == forgot_path(old(self).path(id), drop),
    {
        let i = self.find(id);
        let ghost a = *self;
        proof {
            assert(path_wf(self.paths@[i as int]));
        }
        self.paths.at_mut(i).dcid = None;
        self.paths.at_mut(i).dcids = Ghost(forgot_path(a.path(id), drop).dcids);
        self.paths.at_mut(i).lone = false;
        proof {
            lemma_ran_same(a.paths@[i as int]@, self.paths@[i as int]@);
            reveal(sent_told);
            Paths::lemma_set(a, *self, i as int);
        }
    }

    pub fn peer_used(&self, id: PathId) -> (r: Option<&[u8]>)
        requires
            self.wf(),
            self.has(id),
        ensures
            opt_slice_view(r) == self.path(id).peer_used,
    {
        let i = self.find(id);
        match &self.paths.index(i).peer_used {
            Some(v) => Some(v.as_slice()),
            None => None,
        }
    }

    /// The ID's place in the record, taken now if it has none and one is left; `MAX_HEARD` for an ID that is not recorded.
    fn name_of(&mut self, d: &[u8]) -> (k: usize)
        requires
            old(self).nn <= MAX_HEARD,
            forall|i: int, j: int| 0 <= i < j < old(self).nn ==> (#[trigger] old(self).names@[i])@ != (#[trigger] old(self).names@[j])@,
        ensures
            final(self).paths == old(self).paths,
            final(self).active == old(self).active,
            final(self).hist == old(self).hist,
            final(self).nh == old(self).nh,
            final(self).next == old(self).next,
            final(self).retired == old(self).retired,
            old(self).nn <= final(self).nn <= MAX_HEARD,
            forall|i: int| 0 <= i < old(self).nn ==> #[trigger] final(self).names@[i] == old(self).names@[i],
            forall|i: int, j: int| 0 <= i < j < final(self).nn ==> (#[trigger] final(self).names@[i])@ != (#[trigger] final(self).names@[j])@,
            final(self).nn == old(self).nn || final(self).nn == old(self).nn + 1 && k == old(self).nn && final(self).names@[k as int]@ == d@,
            k <= MAX_HEARD,
            k < MAX_HEARD ==> d@.len() == 8 && k < final(self).nn && final(self).names@[k as int]@ == d@,
            k == MAX_HEARD ==> *final(self) == *old(self) && (d@.len() == 8 ==> old(self).nn == MAX_HEARD && forall|i: int|
                0 <= i < old(self).nn ==> #[trigger] old(self).names@[i]@ != d@),
    {
        if d.len() != 8 {
            return MAX_HEARD;
        }
        let x = [d[0], d[1], d[2], d[3], d[4], d[5], d[6], d[7]];
        assert(x@ =~= d@);
        let mut k: usize = 0;
        while k < self.nn
            invariant
                *self == *old(self),
                self.nn <= MAX_HEARD,
                forall|i: int, j: int| 0 <= i < j < self.nn ==> (#[trigger] self.names@[i])@ != (#[trigger] self.names@[j])@,
                k <= self.nn,
                x@ == d@,
                d@.len() == 8,
                forall|i: int| 0 <= i < k ==> #[trigger] self.names@[i]@ != d@,
            decreases self.nn - k,
        {
            if self.names[k] == x {
                proof { assert(self.names@[k as int] =~= x); }
                return k;
            }
            proof {
                if self.names@[k as int]@ == d@ {
                    assert(self.names@[k as int] =~= x);
                }
            }
            k += 1;
        }
        if k < MAX_HEARD {
            self.names[k] = x;
            self.nn = k + 1;
            proof {
                assert forall|i: int, j: int| 0 <= i < j < self.nn implies (#[trigger] self.names@[i])@ != (#[trigger] self.names@[j])@ by {
                    assert(self.names@[i] == old(self).names@[i]);
                    if j < k {
                        assert(self.names@[j] == old(self).names@[j]);
                    }
                }
            }
        }
        k
    }

    /// Two records with a common bit are two paths the peer used one of our IDs on (`Connection`'s reuse, `conn_paths::none_heard_with`).
    pub proof fn lemma_heard_rebound(&self, p: PathId, q: PathId)
        requires
            self.wf(),
            self.has(p),
            self.has(q),
            self.path(p).heard & self.path(q).heard != 0,
        ensures
            crate::api_spec::cid_hist::cid_rebound(*self, p, q),
    {
        reveal(Paths::heard_ok);
        assert(self.ever(p) && self.ever(q));
        assert(path_heard(self.names@, self.nn as int, self.path(p)));
        assert(path_heard(self.names@, self.nn as int, self.path(q)));
        let k = lemma_bits_meet(self.path(p).heard, self.path(q).heard);
        let x = self.names@[k as int]@;
        assert(self.path(p).peer_dcids.contains(x) && self.path(q).peer_dcids.contains(x));
    }

    /// And the other way, for each ID of our length that the table recorded: two paths that heard it have a common bit.
    pub proof fn lemma_rebound_heard(&self, p: PathId, q: PathId, x: Seq<u8>)
        requires
            self.wf(),
            self.has(p),
            self.has(q),
            self.path(p).peer_dcids.contains(x),
            self.path(q).peer_dcids.contains(x),
            x.len() == 8,
            !self.unrecorded(x),
        ensures
            self.path(p).heard & self.path(q).heard != 0,
    {
        reveal(Paths::heard_ok);
        assert(self.ever(p) && self.ever(q));
        assert(path_heard(self.names@, self.nn as int, self.path(p)));
        assert(path_heard(self.names@, self.nn as int, self.path(q)));
        let k = choose|k: int| 0 <= k < self.nn && #[trigger] self.names@[k]@ == x;
        let (a, b) = (self.path(p).heard, self.path(q).heard);
        assert(bit(a, k as u32) && bit(b, k as u32));
        if a & b == 0 {
            lemma_bits_apart(a, b, k as u32);
        }
    }

    /// The peer used one of the IDs recorded on `p` on `q` too.
    pub fn heard_both(&self, p: PathId, q: PathId) -> (r: bool)
        requires
            self.wf(),
            self.has(p),
            self.has(q),
        ensures
            r == (self.path(p).heard & self.path(q).heard != 0),
    {
        let (i, j) = (self.find(p), self.find(q));
        self.paths.index(i).heard & self.paths.index(j).heard != 0
    }

    /// `SpecPath::heard` of path `id`.
    pub fn heard_of(&self, id: PathId) -> (r: u32)
        requires
            self.wf(),
            self.has(id),
        ensures
            r == self.path(id).heard,
    {
        let i = self.find(id);
        self.paths.index(i).heard
    }

    /// The peer used our CID `d` on path `id`.
    pub fn set_peer_used(&mut self, id: PathId, d: &[u8])
        requires
            old(self).wf(),
            old(self).has(id),
            d@.len() <= MAX_CID_LEN,
        ensures
            final(self).wf(),
            kept(*old(self), *final(self), id),
            final(self).last_validated_spec() == old(self).last_validated_spec(),
            final(self).hist_spec() == old(self).hist_spec(),
            final(self).path(id) == (SpecPath {
                peer_used: Some(d@),
                peer_dcids: old(self).path(id).peer_dcids.push(d@),
                amp_trace: old(self).path(id).amp_trace.push(AmpEv::Used(d@)),
                heard: final(self).path(id).heard,
                ..old(self).path(id)
            }),
    {
        proof { reveal(sent_told); }
        let i = self.find(id);
        let ghost a = *self;
        proof {
            assert(path_wf(self.paths@[i as int]));
            reveal(Paths::heard_ok);
        }
        let k = self.name_of(d);
        let ghost m = *self;
        self.paths.at_mut(i).peer_used = Some(exact_copy(d));
        self.paths.at_mut(i).peer_dcids = Ghost(a.path(id).peer_dcids.push(d@));
        self.paths.at_mut(i).amp.note(Ghost(AmpEv::Used(d@)));
        if k < MAX_HEARD {
            let h = self.paths.index(i).heard;
            self.paths.at_mut(i).heard = h | (1u32 << (k as u32));
        }
        proof {
            assert(a.path(id).peer_dcids.push(d@).last() == d@);
            lemma_ran_step(a.paths@[i as int]@, self.paths@[i as int]@, AmpEv::Used(d@));
            Paths::lemma_set_kept(a, *self, i as int);
            assert(self.names == m.names && self.nn == m.nn);
            Paths::lemma_named(a, *self, id, d@, k as int);
            Paths::lemma_set_wf(a, *self, i as int);
        }
    }

    /// The record after `set_peer_used`: `d` at `k`, its bit set on `id`.
    proof fn lemma_named(a: Paths, b: Paths, id: PathId, d: Seq<u8>, k: int)
        requires
            a.wf(),
            a.has(id),
            kept(a, b, id),
            a.nn <= b.nn <= MAX_HEARD,
            forall|i: int| 0 <= i < a.nn ==> #[trigger] b.names@[i] == a.names@[i],
            forall|i: int, j: int| 0 <= i < j < b.nn ==> (#[trigger] b.names@[i])@ != (#[trigger] b.names@[j])@,
            b.nn == a.nn || b.nn == a.nn + 1 && k == a.nn && b.names@[k]@ == d,
            0 <= k <= MAX_HEARD,
            k < MAX_HEARD ==> d.len() == 8 && k < b.nn && b.names@[k]@ == d && b.path(id).heard == a.path(id).heard | (1u32 << (k as u32)),
            k == MAX_HEARD ==> b.path(id).heard == a.path(id).heard && b.nn == a.nn && (d.len() == 8 ==> a.nn == MAX_HEARD && forall|i: int|
                0 <= i < a.nn ==> #[trigger] a.names@[i]@ != d),
            b.path(id).peer_dcids == a.path(id).peer_dcids.push(d),
        ensures
            b.heard_ok(),
    {
        reveal(Paths::heard_ok);
        a.lemma_wf();
        assert forall|q: PathId| #[trigger] b.ever(q) implies path_heard(b.names@, b.nn as int, b.path(q)) by {
            assert(b.has(q) == a.has(q));
            assert(a.ever(q));
            let p = a.path(q);
            let z = b.path(q);
            assert(path_heard(a.names@, a.nn as int, p));
            if q != id {
                assert(z == p);
                assert forall|j: u32| j < b.nn && z.peer_dcids.contains(#[trigger] b.names@[j as int]@) implies bit(z.heard, j) by {
                    if j >= a.nn {
                        assert(j == k);
                        // `d` is new to the table, so no other path heard it.
                        assert(b.names@[j as int]@ == d && d.len() == 8);
                        assert(p.peer_dcids.contains(d));
                        let w = choose|w: int| 0 <= w < a.nn && #[trigger] a.names@[w]@ == d;
                        assert(b.names@[w]@ == d);
                    } else {
                        assert(a.names@[j as int] == b.names@[j as int]);
                    }
                }
                assert forall|x: Seq<u8>| #[trigger] z.peer_dcids.contains(x) && x.len() == 8 implies b.nn == MAX_HEARD || exists|m: int|
                    0 <= m < b.nn && #[trigger] b.names@[m]@ == x by {
                    if a.nn != MAX_HEARD {
                        let m = choose|m: int| 0 <= m < a.nn && #[trigger] a.names@[m]@ == x;
                        assert(b.names@[m]@ == x);
                    }
                }
            } else {
                let h = p.peer_dcids;
                assert forall|x: Seq<u8>| #[trigger] z.peer_dcids.contains(x) == (h.contains(x) || x == d) by {
                    let g = h.push(d);
                    if h.contains(x) {
                        let m = choose|m: int| 0 <= m < h.len() && h[m] == x;
                        assert(g[m] == x);
                    }
                    if x == d {
                        assert(g[h.len() as int] == x);
                    }
                }
                if k < MAX_HEARD {
                    assert forall|j: u32| j < 32 implies #[trigger] bit(z.heard, j) == (bit(p.heard, j) || j == k) by {
                        lemma_bit_set(p.heard, k as u32, j);
                    }
                }
                assert forall|j: u32| j < 32 && #[trigger] bit(z.heard, j) implies j < b.nn && z.peer_dcids.contains(b.names@[j as int]@) by {
                    if bit(p.heard, j) {
                        assert(a.names@[j as int] == b.names@[j as int]);
                    }
                }
                assert forall|j: u32| j < b.nn && z.peer_dcids.contains(#[trigger] b.names@[j as int]@) implies bit(z.heard, j) by {
                    if j < a.nn {
                        assert(a.names@[j as int] == b.names@[j as int]);
                        if j != k {
                            if b.names@[j as int]@ == d {
                                if k < MAX_HEARD {
                                    assert(b.names@[k]@ == d);
                                }
                            }
                        }
                    }
                }
                assert forall|x: Seq<u8>| #[trigger] z.peer_dcids.contains(x) && x.len() == 8 implies b.nn == MAX_HEARD || exists|m: int|
                    0 <= m < b.nn && #[trigger] b.names@[m]@ == x by {
                    if x == d {
                        if k < MAX_HEARD {
                            assert(b.names@[k]@ == x);
                        }
                    } else if a.nn != MAX_HEARD {
                        let m = choose|m: int| 0 <= m < a.nn && #[trigger] a.names@[m]@ == x;
                        assert(b.names@[m]@ == x);
                    }
                }
            }
        }
    }

    pub open spec fn mtu_ok_spec(&self, id: PathId) -> bool {
        self.path(id).mtu_ok
    }

    /// Path `id`'s MTU is validated: by the handshake, or by an answered challenge whose
    /// datagram reached 1200 bytes.
    pub fn mtu_ok(&self, id: PathId) -> (r: bool)
        requires
            self.wf(),
            self.has(id),
        ensures
            r == self.mtu_ok_spec(id),
    {
        let i = self.find(id);
        self.paths.index(i).mtu_ok
    }

    pub open spec fn mtu_failed_spec(&self, id: PathId) -> bool {
        self.path(id).mtu_failed
    }

    /// Path `id`'s MTU probe expired: it cannot carry 1200 bytes. 3d2's send gate sends only
    /// probes and CONNECTION_CLOSE on it (§14.2, cited there), and never keeps it active.
    pub fn mtu_failed(&self, id: PathId) -> (r: bool)
        requires
            self.wf(),
            self.has(id),
        ensures
            r == self.mtu_failed_spec(id),
    {
        let i = self.find(id);
        self.paths.index(i).mtu_failed
    }

    /// How many more PATH_CHALLENGEs path `id` can take before `on_challenge` drops one.
    pub fn response_room(&self, id: PathId) -> (r: usize)
        requires
            self.wf(),
            self.has(id),
        ensures
            r == MAX_RESPONSES - self.path(id).responses.len(),
    {
        let i = self.find(id);
        proof {
            assert(path_wf(self.paths@[i as int]));
        }
        MAX_RESPONSES - self.paths.index(i).responses.len()
    }

    /// A PATH_RESPONSE is owed on path `id` (`take_response` returns Some).
    pub fn has_response(&self, id: PathId) -> (r: bool)
        requires
            self.wf(),
            self.has(id),
        ensures
            r == (self.path(id).responses.len() > 0),
    {
        let i = self.find(id);
        self.paths.index(i).responses.len() > 0
    }

    /// A PATH_CHALLENGE is owed on path `id` (`take_challenge` returns Some).
    pub fn challenge_owed(&self, id: PathId) -> (r: bool)
        requires
            self.wf(),
            self.has(id),
        ensures
            r == self.path(id).owed,
    {
        let i = self.find(id);
        self.paths.index(i).challenge_owed
    }

    /// Path `id` has a challenge that is owed, or one sent whose time is not over (§8.2.4: `3·pto_us`): no new one goes
    /// there (§9.3).
    pub fn challenge_waits(&self, id: PathId, now: u64) -> (r: bool)
        requires
            self.wf(),
            self.has(id),
        ensures
            r == (self.path(id).challenge is Some && !expired(self.path(id), now)),
    {
        let i = self.find(id);
        match self.paths.index(i).challenge {
            Some((_, end, _)) => self.paths.index(i).challenge_owed || now < end,
            None => false,
        }
    }

    /// How many paths there are.
    pub fn len(&self) -> (r: usize)
        ensures
            r == self.ids().len(),
    {
        self.paths.len()
    }

    /// The id of entry `i`.
    pub fn id_at(&self, i: usize) -> (r: PathId)
        requires
            self.wf(),
            i < self.ids().len(),
        ensures
            r == self.ids()[i as int],
    {
        self.paths.index(i).id
    }
}

impl crate::api::p10a::PathEvictApi for Paths {
    open spec fn paths(&self) -> Paths {
        *self
    }

    /// The oldest path neither active nor the last validated, one not validated before one that is (`victim`).
    fn evict_for_new(&mut self, Tracked(b): Tracked<&mut Budget>) -> (r: Option<PathId>) {
        proof {
            crate::api::cost::lemma_conn_cost_values();
            assert(self.ids().skip(0) =~= self.ids());
        }
        tick(Tracked(b), 1 + 2 * MAX_PATHS as u64);
        let last = self.last_validated();
        let mut i: usize = 0;
        while i < self.paths.len()
            invariant
                b.asked() <= old(b).asked(),
                self.wf(),
                *self == *old(self),
                last == self.last_validated_spec(),
                i <= self.paths@.len(),
                self.ids().len() == self.paths@.len(),
                // The scans' charge; `evict_at` takes its own.
                old(b).n() - b.n() == 1 + 2 * MAX_PATHS,
                b.n() >= c_evict_at(),
                1 + 2 * MAX_PATHS + c_evict_at() <= crate::api::cost::x_conn(0),
                first_unproved(self.ids().skip(i as int), *self) == first_unproved(self.ids(), *self),
            decreases self.paths@.len() - i,
        {
            let id = self.paths.index(i).id;
            let ghost rest = self.ids().skip(i as int);
            proof {
                self.lemma_index(i as int);
                assert(rest[0] == id);
                assert(rest.drop_first() =~= self.ids().skip(i + 1));
            }
            let validated = matches!(self.paths.index(i).state, PathState::Validated);
            let kept = match last {
                Some(q) => q == id,
                None => false,
            };
            if id != self.active && !kept && !validated {
                self.evict_at(i, Tracked(b));
                return Some(id);
            }
            i += 1;
        }
        proof {
            assert(self.ids().skip(i as int).len() == 0);
            assert(first_unproved(self.ids(), *self) is None);
            assert(self.ids().skip(0) =~= self.ids());
        }
        let mut j: usize = 0;
        while j < self.paths.len()
            invariant
                b.asked() <= old(b).asked(),
                self.wf(),
                *self == *old(self),
                last == self.last_validated_spec(),
                j <= self.paths@.len(),
                self.ids().len() == self.paths@.len(),
                old(b).n() - b.n() == 1 + 2 * MAX_PATHS,
                b.n() >= c_evict_at(),
                1 + 2 * MAX_PATHS + c_evict_at() <= crate::api::cost::x_conn(0),
                first_unproved(self.ids(), *self) is None,
                // Those passed over are the two that are spared.
                forall|k: int| 0 <= k < j ==> #[trigger] self.ids()[k] == self.active_spec() || last == Some(self.ids()[k]),
                first_evictable(self.ids().skip(j as int), *self) == first_evictable(self.ids(), *self),
            decreases self.paths@.len() - j,
        {
            let id = self.paths.index(j).id;
            let ghost rest = self.ids().skip(j as int);
            proof {
                self.lemma_index(j as int);
                assert(rest[0] == id);
                assert(rest.drop_first() =~= self.ids().skip(j + 1));
            }
            let kept = match last {
                Some(q) => q == id,
                None => false,
            };
            if id != self.active && !kept {
                self.evict_at(j, Tracked(b));
                return Some(id);
            }
            j += 1;
        }
        proof {
            assert(self.ids().skip(j as int).len() == 0);
            // three paths or more are not all spared
            if self.ids().len() >= 3 {
                self.lemma_wf();
                let ids = self.ids();
                assert(ids[0] != ids[1] && ids[0] != ids[2] && ids[1] != ids[2]);
                assert(ids[0] == self.active_spec() || last == Some(ids[0]));
                assert(ids[1] == self.active_spec() || last == Some(ids[1]));
                assert(ids[2] == self.active_spec() || last == Some(ids[2]));
            }
        }
        None
    }
}

/// `replace_path`'s bound: the two scans (the victim's index, the slot's freshness), and `evict_at`.
pub open spec fn c_replace_path() -> nat {
    2 * MAX_PATHS as nat + c_evict_at()
}

/// `evict_at`'s bound: the history's and the table's entries shifted down, and the dropped path's three frees (its response ring, `dcid` and
/// `peer_used`).
pub open spec fn c_evict_at() -> nat {
    2 * MAX_PATHS as nat + 3
}

} // verus!
#[cfg(feature = "test-support")]
impl Paths {
    /// Test support: the allocated capacities of the path list and of path `id`'s response
    /// list. Verus models `Vec` length, not capacity (TRUSTED.md).
    #[doc(hidden)]
    pub fn capacities(&self, id: PathId) -> (usize, usize) {
        let mut r = 0;
        for p in self.paths.to_refs() {
            if p.id == id {
                r = p.responses.cap();
            }
        }
        (self.paths.capacity(), r)
    }
}

const _: () = assert!(core::mem::size_of::<byteq::capvec::Slot<Path>>() <= PATH_BYTES);

// `path_heap`'s slot of the PATH_RESPONSE ring.
const _: () = assert!(core::mem::size_of::<Option<[u8; 8]>>() <= 16);
