//! Connection IDs (RFC 9000 §5.1, §19.15, §19.16): the CIDs we issue to the peer
//! (`LocalCids`, with their stateless reset tokens, §10.3.2) and the CIDs the peer issues to
//! us (`PeerCids`). Every CID we issue is fresh shell randomness (getrandom); its reset token is
//! `rfc_reset_token` of it under the server's static key (stateless.rs), so the server can still
//! make the token from the CID alone once the connection is gone.
use vstd::prelude::*;
use vstd::slice::{slice_subrange, slice_to_vec};
// Used only in ghost code (VARINT_MAX), which a plain `cargo build` erases.
#[allow(unused_imports)]
use wire::varint::*;

use crate::mem::exact_copy;
#[cfg(verus_keep_ghost)]
use crate::ask::m_cid;
use crate::cid_evict::EvictedCids;
use crate::codes::*;
use crate::frame::*;
use crate::route::ct_eq_token;
use crate::smallq::SmallQ;
use crate::stateless::{reset_token, TOKEN_WORK};
#[cfg(verus_keep_ghost)]
use crate::stateless::rfc_reset_token;
use byteq::budget::{tick, Budget};
use byteq::capvec::CapVec;
use byteq::wipe::wipe16;
#[cfg(verus_keep_ghost)]
use byteq::wipe::zeroed;

#[cfg(verus_keep_ghost)]
use crate::cid_went::*;

verus! {

//= https://www.rfc-editor.org/rfc/rfc9000#section-5.1
//= type=exception
//= reason=Our connection IDs are 8 bytes (LOCAL_CID_LEN); we never use zero-length connection IDs.
//# An
//# endpoint MUST NOT use the same IP address and port for multiple
//# concurrent connections with zero-length connection IDs, unless it is
//# certain that those protocol features are not in use.
/// The length of every connection ID we issue.
pub const LOCAL_CID_LEN: usize = 8;

/// At most this many of our CIDs are active at once, whatever the peer's limit.
pub const ISSUE_CAP_ACTIVE: u64 = 4;

/// How long after a draw that repeated an ID before the next (µs): the timer's own granularity (RFC 9002 §6.1.2).
pub const REDRAW_WAIT: u64 = 1_000;

// Lifetime cap on CIDs issued (§5.1.1 MAY).
pub const ISSUE_CAP_LIFETIME: usize = 16;

/// The highest local `active_connection_id_limit` that `local_tp_ok` allows.
pub const PEER_CID_CAP: u64 = 8;

/// The RETIRE_CONNECTION_IDs sent and not yet acknowledged: the list's slots.
pub const RETIRE_SLOTS: usize = 2 * PEER_CID_CAP as usize;

// =============================================================================
// Costs: one unit a table entry read, compared or moved, whatever its fixed size (a CID is at most 20 bytes, a token 16).
// =============================================================================

/// A lookup among our active CIDs (`LocalCids::is_active`).
pub open spec fn c_lc_find() -> nat {
    ISSUE_CAP_ACTIVE as nat
}

/// `LocalCids::issue`: the token's MAC, the scan of every CID ever issued, and the entry's three pushes.
pub open spec fn c_lc_issue() -> nat {
    TOKEN_WORK as nat + ISSUE_CAP_LIFETIME as nat + 3
}

/// `LocalCids::on_retire`: the lookup, the shift of the entries after the retired one, and the owed list's scan and removal.
pub open spec fn c_lc_retire() -> nat {
    2 * c_lc_find() + 2 * (ISSUE_CAP_LIFETIME as nat + 1)
}

/// `LocalCids::on_frame_lost`: the lookup, the owed list's scan and its push.
pub open spec fn c_lc_lost() -> nat {
    c_lc_find() + ISSUE_CAP_LIFETIME as nat + 2
}

/// One walk over the peer's active CIDs (`PeerCids::is_active`, `current`, `use_next`).
pub open spec fn c_pc_walk() -> nat {
    PEER_CID_CAP as nat
}

/// `PeerCids::retire_prefix`: the entries dropped and the evicted CIDs' ranges pruned (the numbers owed are a range).
pub open spec fn c_pc_prefix() -> nat {
    c_pc_walk() + crate::cid_evict::c_retire()
}

/// `PeerCids::on_unseen_cid`: `on_new_cid` without the scan for a repeat or clash and the count of the entries retired.
pub open spec fn c_new_unseen() -> nat {
    crate::cid_evict::EVICT_GONE_CAP as nat + c_pc_prefix() + 2 * c_pc_walk() + c_pc_walk() + 1
}

/// `PeerCids::on_new_cid`: the scan for a repeat or clash, the count of the entries retired, their retirement, the new
/// entry's place and insertion, and the walk to `current`.
pub open spec fn c_pc_new() -> nat {
    2 * c_pc_walk() + crate::cid_evict::EVICT_GONE_CAP as nat + c_pc_prefix() + 2 * c_pc_walk() + c_pc_walk() + 1
}

/// `PeerCids::retire_acked` and `retire_lost`: the sent list's scan and shift, and a push on the owed list.
pub open spec fn c_pc_retired() -> nat {
    4 * PEER_CID_CAP as nat + 1 + crate::cid_evict::c_settle()
}

// =============================================================================
// Our connection IDs
// =============================================================================

/// One of our active CIDs: (sequence number, CID, stateless reset token).
pub type LocalEntry = (u64, [u8; 8], [u8; 16]);

pub open spec fn local_has_seq(a: Seq<LocalEntry>, s: u64) -> bool {
    exists|i: int| 0 <= i < a.len() && (#[trigger] a[i]).0 == s
}

/// Our connection ID numbered `s` was issued and is in use no longer.
pub open spec fn id_ended(l: LocalCids, s: u64) -> bool {
    s < l.issued().len() && !local_has_seq(l.active_spec(), s)
}

/// From `l` to `l2` no ID of ours went out of use, and none came back into it.
#[verifier::opaque]
pub open spec fn ids_stay(l: LocalCids, l2: LocalCids) -> bool {
    &&& forall|s: u64| #[trigger] id_ended(l2, s) ==> id_ended(l, s)
    &&& forall|s: u64| #[trigger] id_ended(l, s) ==> id_ended(l2, s)
}

/// How many of the IDs sent, `t`, are not in use by `a`: a NEW_CONNECTION_ID of an ID in use leaves it as it is.
pub open spec fn ids_stale(t: Seq<(u64, Seq<u8>)>, a: Seq<LocalEntry>) -> nat
    decreases t.len(),
{
    if t.len() == 0 {
        0
    } else {
        ids_stale(t.drop_last(), a) + if local_has_seq(a, t.last().0) { 0nat } else { 1nat }
    }
}

pub proof fn lemma_stale_push(t: Seq<(u64, Seq<u8>)>, a: Seq<LocalEntry>, x: (u64, Seq<u8>))
    requires
        local_has_seq(a, x.0),
    ensures
        ids_stale(t.push(x), a) == ids_stale(t, a),
{
    assert(t.push(x).drop_last() =~= t);
}

/// So all that were sent since are in use.
pub proof fn lemma_stale_none(t: Seq<(u64, Seq<u8>)>, y: Seq<(u64, Seq<u8>)>, a: Seq<LocalEntry>)
    requires
        ids_stale(t + y, a) <= ids_stale(t, a),
    ensures
        ids_stale(t + y, a) == ids_stale(t, a),
        forall|i: int| 0 <= i < y.len() ==> local_has_seq(a, (#[trigger] y[i]).0),
    decreases y.len(),
{
    if y.len() > 0 {
        assert((t + y).drop_last() =~= t + y.drop_last());
        lemma_stale_none(t, y.drop_last(), a);
        assert forall|i: int| 0 <= i < y.len() implies local_has_seq(a, (#[trigger] y[i]).0) by {
            if i < y.len() - 1 {
                assert(y.drop_last()[i] == y[i]);
            }
        }
    } else {
        assert(t + y =~= t);
    }
}

pub broadcast proof fn lemma_stay_same(l: LocalCids, l2: LocalCids)
    requires
        l2.active_spec() == l.active_spec(),
        l2.ever_spec() == l.ever_spec(),
    ensures
        #[trigger] ids_stay(l, l2),
{
    reveal(ids_stay);
}

pub proof fn lemma_stay_trans(l: LocalCids, m: LocalCids, l2: LocalCids)
    requires
        ids_stay(l, m),
        ids_stay(m, l2),
    ensures
        ids_stay(l, l2),
{
    reveal(ids_stay);
}

pub open spec fn local_has_cid(a: Seq<LocalEntry>, c: Seq<u8>) -> bool {
    exists|i: int| 0 <= i < a.len() && (#[trigger] a[i]).1@ == c
}

pub open spec fn ever_has_cid(v: Seq<([u8; 8], [u8; 16])>, c: Seq<u8>) -> bool {
    exists|i: int| 0 <= i < v.len() && (#[trigger] v[i]).0@ == c
}

pub open spec fn ever_has_token(v: Seq<([u8; 8], [u8; 16])>, t: Seq<u8>) -> bool {
    exists|i: int| 0 <= i < v.len() && (#[trigger] v[i]).1@ == t
}

/// An ID more may be issued under the peer's limit `limit` and ours.
pub open spec fn room_for_id(l: LocalCids, limit: u64) -> bool {
    &&& l.active_spec().len() < limit
    &&& l.active_spec().len() < ISSUE_CAP_ACTIVE
    &&& l.ever_spec().len() < ISSUE_CAP_LIFETIME
}

/// One of the first `n` draws of `rand` held a connection ID issued before, or one whose reset token was (`LocalCids::issue` refuses it).
pub open spec fn draw_refused(l: LocalCids, rand: Seq<u8>, n: int) -> bool {
    exists|j: int| 0 <= j < n && (ever_has_cid(l.ever_spec(), #[trigger] rand.subrange(24 * j, 24 * j + 8))
        || ever_has_token(l.ever_spec(), rfc_reset_token(l.reset_key_spec(), rand.subrange(24 * j, 24 * j + 8))))
}

/// Draw `j` of `rand` holds the ID numbered `e`, or one with its reset token.
pub open spec fn draw_clashes(l: LocalCids, rand: Seq<u8>, j: int, e: int) -> bool {
    l.ever_spec()[e].0@ == rand.subrange(24 * j, 24 * j + 8)
        || l.ever_spec()[e].1@ == rfc_reset_token(l.reset_key_spec(), rand.subrange(24 * j, 24 * j + 8))
}

/// One of `rand`'s four draws clashed with an ID issued before the first `m`, or with another draw of `rand`: a real repeat,
/// not the ID that a draw itself became.
pub open spec fn draw_repeated(l: LocalCids, m: int, rand: Seq<u8>) -> bool {
    exists|j: int, e: int| 0 <= j < 4 && 0 <= e < l.ever_spec().len() && #[trigger] draw_clashes(l, rand, j, e) && (e < m
        || exists|c: int| 0 <= c < 4 && c != j && l.ever_spec()[e].0@ == #[trigger] rand.subrange(24 * c, 24 * c + 8))
}

/// A draw refused before any was issued is a repeat.
pub proof fn lemma_refused_repeated(l: LocalCids, rand: Seq<u8>)
    requires
        draw_refused(l, rand, 4),
    ensures
        draw_repeated(l, l.ever_spec().len() as int, rand),
{
    let j = choose|j: int| 0 <= j < 4 && (ever_has_cid(l.ever_spec(), #[trigger] rand.subrange(24 * j, 24 * j + 8))
        || ever_has_token(l.ever_spec(), rfc_reset_token(l.reset_key_spec(), rand.subrange(24 * j, 24 * j + 8))));
    let c = rand.subrange(24 * j, 24 * j + 8);
    let v = l.ever_spec();
    let e = if ever_has_cid(v, c) {
        choose|e: int| 0 <= e < v.len() && (#[trigger] v[e]).0@ == c
    } else {
        choose|e: int| 0 <= e < v.len() && (#[trigger] v[e]).1@ == rfc_reset_token(l.reset_key_spec(), c)
    };
    assert(draw_clashes(l, rand, j, e));
}

/// A repeat stands once one more ID is issued.
pub proof fn lemma_repeated_on(l: LocalCids, l2: LocalCids, m: int, rand: Seq<u8>)
    requires
        draw_repeated(l, m, rand),
        l2.reset_key_spec() == l.reset_key_spec(),
        l2.ever_spec().len() == l.ever_spec().len() + 1,
        l2.ever_spec().drop_last() == l.ever_spec(),
    ensures
        draw_repeated(l2, m, rand),
{
    let (j, e) = choose|j: int, e: int| 0 <= j < 4 && 0 <= e < l.ever_spec().len() && #[trigger] draw_clashes(l, rand, j, e) && (e < m
        || exists|c: int| 0 <= c < 4 && c != j && l.ever_spec()[e].0@ == #[trigger] rand.subrange(24 * c, 24 * c + 8));
    assert(l2.ever_spec()[e] == l2.ever_spec().drop_last()[e]);
    assert(draw_clashes(l2, rand, j, e));
}

/// Every reset token of `v` is the one its CID has under the static key `key`. Opaque (rlimit): the
/// connection's proofs carry it whole.
#[verifier::opaque]
pub open spec fn tokens_of_key(key: Seq<u8>, v: Seq<([u8; 8], [u8; 16])>) -> bool {
    forall|i: int| 0 <= i < v.len() ==> (#[trigger] v[i]).1@ == rfc_reset_token(key, v[i].0@)
}

/// RETIRE_CONNECTION_ID(`seq`) in a packet to `dcid` breaks RFC 9000 §19.16: a sequence number above every one sent, or
/// the one naming `dcid`.
pub open spec fn rfc_retire_cid_bad(max_sent: u64, active: Seq<LocalEntry>, seq: u64, dcid: Seq<u8>) -> bool {
    seq > max_sent || exists|i: int| 0 <= i < active.len() && (#[trigger] active[i]).0 == seq && active[i].1@ == dcid
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-19.16
//# Receipt of a RETIRE_CONNECTION_ID frame containing a sequence number
//# greater than any previously sent to the peer MUST be treated as a
//# connection error of type PROTOCOL_VIOLATION.
/// Rule 5: the error of a RETIRE_CONNECTION_ID frame.
pub open spec fn allowed_retire_cid_err(max_sent: u64, active: Seq<LocalEntry>, seq: u64, dcid: Seq<u8>, e: u64) -> bool {
    e == PROTOCOL_VIOLATION && rfc_retire_cid_bad(max_sent, active, seq, dcid)
}

/// `allowed_retire_cid_err` is not vacuous: retiring a sent, already retired sequence number is no error.
pub proof fn lemma_allowed_retire_cid_err_rejects(max_sent: u64, active: Seq<LocalEntry>, seq: u64, dcid: Seq<u8>, e: u64)
    requires
        seq <= max_sent,
        !local_has_seq(active, seq),
    ensures
        !allowed_retire_cid_err(max_sent, active, seq, dcid, e),
{
}

/// T7: a slot of the local CIDs (`LocalEntry`), of the issued CIDs (CID and reset token), and of the peer CIDs' ring
/// (`Option<PeerEntry>`), its CID's buffer not included (rustc checks each, at the end of this file).
pub const LOCAL_ENTRY_BYTES: usize = 32;

pub const EVER_ENTRY_BYTES: usize = 24;

pub const PEER_ENTRY_BYTES: usize = 56;

/// The most our CIDs hold.
pub open spec fn local_cids_mem() -> nat {
    (LOCAL_ENTRY_BYTES as nat) * (ISSUE_CAP_ACTIVE as nat) + (EVER_ENTRY_BYTES as nat) * (ISSUE_CAP_LIFETIME as nat) + (
    crate::mem::U64_SLOT_BYTES as nat) * (ISSUE_CAP_LIFETIME as nat + 1)
}

/// The most the peer's CIDs hold, the evicted paths' included.
pub open spec fn peer_cids_mem() -> nat {
    (PEER_CID_CAP as nat) * (PEER_ENTRY_BYTES as nat + MAX_CID_LEN as nat) + (crate::mem::U64_SLOT_BYTES as nat) * (2
        * (PEER_CID_CAP as nat) + 1) + 8 * 2 * (PEER_CID_CAP as nat) + crate::cid_evict::evict_mem()
}

/// The connection IDs we issue. Sequence number `s` names `ever[s]`; seq 0 is our handshake
/// Source Connection ID, whose token goes in our `stateless_reset_token` transport parameter.
pub struct LocalCids {
    /// Issued and not retired by the peer, ascending sequence number.
    active: CapVec<LocalEntry>,
    /// Every (CID, token) ever issued, indexed by sequence number.
    ever: CapVec<([u8; 8], [u8; 16])>,
    next_seq: u64,
    /// The highest sequence number sent to the peer (seq 0 travels in the handshake).
    max_sent: u64,
    /// Sequence numbers whose NEW_CONNECTION_ID frame is owed, each still active.
    pending: SmallQ<u64>,
    /// The (sequence number, CID) of each NEW_CONNECTION_ID frame sent, in order.
    sent: Ghost<Seq<(u64, Seq<u8>)>>,
    /// The server's static key for reset tokens (`stateless::ResetKey`), the same all the connection's life.
    key: [u8; 16],
}

/// The connection's copy of the server's static key is zeroed when it goes: it makes every connection's tokens.
impl Drop for LocalCids {
    fn drop(&mut self)
        opens_invariants none
        no_unwind
    {
        wipe16(&mut self.key);
        assert(self.key@ == zeroed(16));
    }
}

/// `LocalCids::wf`'s part on the frames sent: the highest sequence number is one of theirs, each active CID up to it
/// was sent, and those above it are owed in order.
#[verifier::opaque]
pub open spec fn local_sent_ok(active: Seq<LocalEntry>, pending: Seq<u64>, max_sent: u64, sent: Seq<(u64, Seq<u8>)>) -> bool {
    &&& max_sent == 0 || exists|i: int| 0 <= i < sent.len() && (#[trigger] sent[i]).0 == max_sent
    &&& forall|i: int| 0 <= i < sent.len() ==> (#[trigger] sent[i]).0 <= max_sent
    &&& forall|i: int| 0 <= i < active.len() ==> {
        let e = #[trigger] active[i];
        if e.0 > max_sent { pending.contains(e.0) } else { e.0 == 0 || sent.contains((e.0, e.1@)) }
    }
    &&& forall|i: int, j: int| 0 <= i < j < pending.len() && #[trigger] pending[j] > max_sent ==> #[trigger] pending[i] < pending[j]
}

/// The highest sequence number in `t`, 0 (the handshake's connection ID, §5.1.1) if there is none.
pub open spec fn ids_top(t: Seq<(u64, Seq<u8>)>) -> u64
    decreases t.len(),
{
    if t.len() == 0 {
        0
    } else if t.last().0 > ids_top(t.drop_last()) {
        t.last().0
    } else {
        ids_top(t.drop_last())
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-5.1.1
//# The sequence number on
//# each newly issued connection ID MUST increase by 1.
/// The NEW_CONNECTION_ID frames `t`, as (sequence number, CID), number the connection IDs as §5.1.1 has it: each repeats an
/// earlier one, or has the next number.
pub open spec fn ids_in_step(t: Seq<(u64, Seq<u8>)>) -> bool
    decreases t.len(),
{
    t.len() == 0 || ids_in_step(t.drop_last()) && (t.drop_last().contains(t.last()) || t.last().0 == ids_top(t.drop_last()) + 1)
}

/// `LocalCids::wf`'s part on the order of the frames sent: every ID issued and not sent is owed, and every one up to the
/// highest number sent was sent.
#[verifier::opaque]
pub open spec fn local_steps_ok(pending: Seq<u64>, ever: Seq<([u8; 8], [u8; 16])>, m: u64, t: Seq<(u64, Seq<u8>)>) -> bool {
    &&& forall|s: u64| m < s < ever.len() ==> #[trigger] pending.contains(s)
    &&& ids_in_step(t) && ids_top(t) == m
    &&& forall|s: u64| 1 <= s <= m ==> #[trigger] sent_no(ever, t, s)
}

/// In frames numbered so, a number names one ID.
proof fn lemma_step_one(t: Seq<(u64, Seq<u8>)>, s: u64, a: Seq<u8>, b: Seq<u8>)
    requires
        ids_in_step(t),
        t.contains((s, a)),
        t.contains((s, b)),
    ensures
        a == b,
        1 <= s <= ids_top(t),
    decreases t.len(),
{
    let (q, e) = (t.drop_last(), t.last());
    assert(t.len() > 0);
    assert forall|x: Seq<u8>| t.contains((s, x)) implies q.contains((s, x)) || e == (s, x) by {
        let i = choose|i: int| 0 <= i < t.len() && t[i] == (s, x);
        if i < q.len() {
            assert(q[i] == t[i]);
        }
    }
    if q.contains((s, a)) && q.contains((s, b)) {
        lemma_step_one(q, s, a, b);
    } else if q.contains((s, a)) {
        lemma_step_one(q, s, a, a);
    } else if q.contains((s, b)) {
        lemma_step_one(q, s, b, b);
    }
}

/// The ID issued as number `s` was sent.
pub open spec fn sent_no(ever: Seq<([u8; 8], [u8; 16])>, t: Seq<(u64, Seq<u8>)>, s: u64) -> bool {
    t.contains((s, ever[s as int].0@))
}

/// The first frame owed is sent: an ID sent before, or the next.
proof fn lemma_steps_next(p0: Seq<u64>, ever: Seq<([u8; 8], [u8; 16])>, m0: u64, t0: Seq<(u64, Seq<u8>)>)
    requires
        p0.len() > 0,
        p0[0] != 0,
        p0[0] < ever.len(),
        local_steps_ok(p0, ever, m0, t0),
        forall|i: int, j: int| 0 <= i < j < p0.len() && #[trigger] p0[j] > m0 ==> #[trigger] p0[i] < p0[j],
    ensures
        local_steps_ok(
            p0.drop_first(),
            ever,
            if p0[0] > m0 { p0[0] } else { m0 },
            t0.push((p0[0], ever[p0[0] as int].0@)),
        ),
{
    reveal(local_steps_ok);
    let (s, p) = (p0[0], p0.drop_first());
    let x = (s, ever[s as int].0@);
    let (t, m) = (t0.push(x), if s > m0 { s } else { m0 });
    assert(t.drop_last() =~= t0);
    if s <= m0 {
        assert(sent_no(ever, t0, s));
    } else if s > m0 + 1 {
        let n = (m0 + 1) as u64;
        assert(p0.contains(n));
        let w = choose|w: int| 0 <= w < p0.len() && p0[w] == n;
        assert(p0[0] < p0[w]);
    }
    assert forall|q: u64| m < q < ever.len() implies #[trigger] p.contains(q) by {
        assert(p0.contains(q));
        let w = choose|w: int| 0 <= w < p0.len() && p0[w] == q;
        assert(p[w - 1] == q);
    }
    assert forall|q: u64| 1 <= q <= m implies #[trigger] sent_no(ever, t, q) by {
        if q <= m0 {
            assert(sent_no(ever, t0, q));
            let w = choose|w: int| 0 <= w < t0.len() && t0[w] == (q, ever[q as int].0@);
            assert(t[w] == t0[w]);
        } else {
            assert(t[t0.len() as int] == x);
        }
    }
}

/// `pending` loses no number above `m`, and `ever` stays or gains one that is owed.
proof fn lemma_steps_kept(p0: Seq<u64>, p: Seq<u64>, e0: Seq<([u8; 8], [u8; 16])>, ever: Seq<([u8; 8], [u8; 16])>, m: u64, t: Seq<(u64, Seq<u8>)>)
    requires
        local_steps_ok(p0, e0, m, t),
        m < e0.len() <= ever.len(),
        ever.take(e0.len() as int) == e0,
        forall|s: u64| m < s < ever.len() && #[trigger] p0.contains(s) ==> p.contains(s),
        forall|s: u64| e0.len() <= s < ever.len() ==> #[trigger] p.contains(s),
    ensures
        local_steps_ok(p, ever, m, t),
{
    reveal(local_steps_ok);
    assert forall|s: u64| m < s < ever.len() implies #[trigger] p.contains(s) by {
        if s < e0.len() {
            assert(p0.contains(s));
        }
    }
    assert forall|s: u64| 1 <= s <= m implies #[trigger] sent_no(ever, t, s) by {
        assert(sent_no(e0, t, s));
        assert(ever.take(e0.len() as int)[s as int] == ever[s as int]);
    }
}

/// `x` is before `y` in `s`.
spec fn pair_of(s: Seq<u64>, x: u64, y: u64) -> bool {
    exists|i: int, j: int| 0 <= i < j < s.len() && #[trigger] s[i] == x && #[trigger] s[j] == y
}

/// `t` keeps the order of `s`. Opaque: its `exists` over `s` feeds the quantifiers of `LocalCids::wf` (`on_retire` ran
/// away under one seed).
#[verifier::opaque]
spec fn order_kept(s: Seq<u64>, t: Seq<u64>) -> bool {
    forall|x: int, y: int| 0 <= x < y < t.len() ==> pair_of(s, #[trigger] t[x], #[trigger] t[y])
}

/// Past the removal of entry `i`, what is owed is its number or an active ID's.
proof fn lemma_retired_pending(a0: Seq<LocalEntry>, p0: Seq<u64>, i: int)
    requires
        0 <= i < a0.len(),
        forall|j: int| 0 <= j < p0.len() ==> local_has_seq(a0, #[trigger] p0[j]),
    ensures
        forall|j: int| 0 <= j < p0.len() ==> (#[trigger] p0[j]) == a0[i].0 || local_has_seq(a0.remove(i), p0[j]),
{
    assert forall|j: int| 0 <= j < p0.len() implies (#[trigger] p0[j]) == a0[i].0
        || local_has_seq(a0.remove(i), p0[j]) by {
        let w = choose|w: int| 0 <= w < a0.len() && (#[trigger] a0[w]).0 == p0[j];
        if w != i {
            let wn = if w < i { w } else { w - 1 };
            assert(a0.remove(i)[wn] == a0[w]);
        }
    }
}

/// An active CID is retired, and its frame owed no longer.
proof fn lemma_sent_retired(a0: Seq<LocalEntry>, p0: Seq<u64>, p: Seq<u64>, m: u64, t: Seq<(u64, Seq<u8>)>, i: int)
    requires
        0 <= i < a0.len(),
        local_sent_ok(a0, p0, m, t),
        order_kept(p0, p),
        forall|j: int| 0 <= j < a0.len() && j != i ==> (#[trigger] a0[j]).0 != a0[i].0,
        forall|x: u64| #[trigger] p.contains(x) <==> p0.contains(x) && x != a0[i].0,
    ensures
        local_sent_ok(a0.remove(i), p, m, t),
{
    reveal(order_kept);
    reveal(local_sent_ok);
    let a = a0.remove(i);
    assert forall|j: int| 0 <= j < a.len() implies {
        let e = #[trigger] a[j];
        if e.0 > m { p.contains(e.0) } else { e.0 == 0 || t.contains((e.0, e.1@)) }
    } by {
        let jo = if j < i { j } else { j + 1 };
        assert(a[j] == a0[jo]);
        assert(a0[jo].0 > m ==> p0.contains(a0[jo].0));
    }
    assert forall|x: int, y: int| 0 <= x < y < p.len() && #[trigger] p[y] > m implies #[trigger] p[x] < p[y] by {
        assert(pair_of(p0, p[x], p[y]));
        let (xo, yo) = choose|xo: int, yo: int| 0 <= xo < yo < p0.len() && #[trigger] p0[xo] == p[x] && #[trigger] p0[yo] == p[y];
        assert(p0[xo] < p0[yo]);
    }
}

/// The first frame owed is sent.
proof fn lemma_sent_next(a: Seq<LocalEntry>, p0: Seq<u64>, m0: u64, t0: Seq<(u64, Seq<u8>)>, c: Seq<u8>)
    requires
        p0.len() > 0,
        local_sent_ok(a, p0, m0, t0),
        forall|i: int| 0 <= i < a.len() && (#[trigger] a[i]).0 == p0[0] ==> a[i].1@ == c,
    ensures
        local_sent_ok(a, p0.drop_first(), if p0[0] > m0 { p0[0] } else { m0 }, t0.push((p0[0], c))),
{
    reveal(local_sent_ok);
    let (s, p) = (p0[0], p0.drop_first());
    let (t, m) = (t0.push((s, c)), if s > m0 { s } else { m0 });
    assert(t[t0.len() as int].0 == s);
    if m != 0 && m == m0 {
        let w = choose|w: int| 0 <= w < t0.len() && (#[trigger] t0[w]).0 == m0;
        assert(t[w].0 == m);
    }
    assert forall|i: int| 0 <= i < a.len() implies {
        let e = #[trigger] a[i];
        if e.0 > m { p.contains(e.0) } else { e.0 == 0 || t.contains((e.0, e.1@)) }
    } by {
        let e = a[i];
        if e.0 > m0 {
            let w = choose|w: int| 0 <= w < p0.len() && p0[w] == e.0;
            if w > 0 {
                assert(p0[0] < p0[w]);
                assert(p[w - 1] == e.0);
            } else {
                assert(t[t0.len() as int] == (e.0, e.1@));
            }
        } else if e.0 != 0 {
            let w = choose|w: int| 0 <= w < t0.len() && t0[w] == (e.0, e.1@);
            assert(t[w] == (e.0, e.1@));
        }
    }
    assert forall|i: int, j: int| 0 <= i < j < p.len() && #[trigger] p[j] > m implies #[trigger] p[i] < p[j] by {
        assert(p0[i + 1] < p0[j + 1]);
    }
}

impl LocalCids {
    /// What dropping it visits and frees, a term per buffer (no `..`: a new field fails to compile until it has one).
    pub closed spec fn drop_work(&self) -> nat {
        let LocalCids { active: _active, ever: _ever, next_seq: _, max_sent: _, pending, sent: _, key: _ } = *self;
        // `active`: `Copy` elements.
        1
        // `ever`: `Copy` elements.
        + 1
        + pending.drop_work()
        // The key's wipe (`Drop`).
        + 1
    }

    /// T7: the heap bytes held, a term per buffer (no `..`), each at its capacity.
    pub closed spec fn heap_bytes(&self) -> nat {
        let LocalCids { active, ever, next_seq: _, max_sent: _, pending, sent: _, key: _ } = *self;
        (LOCAL_ENTRY_BYTES as nat) * active.cap() + (EVER_ENTRY_BYTES as nat) * ever.cap() + (
        crate::mem::U64_SLOT_BYTES as nat) * pending.cap_spec()
    }

    pub proof fn lemma_heap(&self)
        requires
            self.wf(),
        ensures
            self.heap_bytes() <= local_cids_mem(),
    {
    }

    pub proof fn lemma_drop_work(&self)
        requires
            self.wf(),
        ensures
            self.drop_work() == ISSUE_CAP_LIFETIME + 5,
    {
        self.pending.lemma_drop_work();
    }

    pub closed spec fn wf(&self) -> bool {
        &&& self.active.wf() && self.active.cap() == ISSUE_CAP_ACTIVE
        &&& self.ever.wf() && self.ever.cap() == ISSUE_CAP_LIFETIME
        &&& self.ever@.len() <= ISSUE_CAP_LIFETIME
        &&& tokens_of_key(self.key@, self.ever@)
        &&& self.next_seq == self.ever@.len()
        &&& self.max_sent < self.next_seq
        &&& forall|i: int, j: int|
            0 <= i < j < self.ever@.len() ==> (#[trigger] self.ever@[i]).0@ != (
            #[trigger] self.ever@[j]).0@ && self.ever@[i].1@ != self.ever@[j].1@
        &&& self.active@.len() <= ISSUE_CAP_ACTIVE
        &&& forall|i: int, j: int|
            0 <= i < j < self.active@.len() ==> (#[trigger] self.active@[i]).0 < (
            #[trigger] self.active@[j]).0
        &&& forall|i: int|
            0 <= i < self.active@.len() ==> {
                &&& (#[trigger] self.active@[i]).0 < self.next_seq
                &&& self.ever@[self.active@[i].0 as int] == (self.active@[i].1, self.active@[i].2)
            }
        &&& self.pending.wf() && self.pending.cap_spec() == ISSUE_CAP_LIFETIME + 1
        &&& self.pending@.no_duplicates()
        &&& forall|i: int|
            0 <= i < self.pending@.len() ==> local_has_seq(self.active@, #[trigger] self.pending@[i])
        &&& local_sent_ok(self.active@, self.pending@, self.max_sent, self.sent@)
        &&& local_steps_ok(self.pending@, self.ever@, self.max_sent, self.sent@) && !self.pending@.contains(0)
    }

    /// The (sequence number, CID) of each NEW_CONNECTION_ID frame sent, in order.
    pub closed spec fn sent_spec(&self) -> Seq<(u64, Seq<u8>)> {
        self.sent@
    }

    /// Active CIDs (issued, not retired), ascending sequence number.
    pub closed spec fn active_spec(&self) -> Seq<LocalEntry> {
        self.active@
    }

    /// Every (CID, token) ever issued, by sequence number.
    pub closed spec fn ever_spec(&self) -> Seq<([u8; 8], [u8; 16])> {
        self.ever@
    }

    /// The static key its reset tokens are made with.
    pub closed spec fn reset_key_spec(&self) -> Seq<u8> {
        self.key@
    }

    /// The CID issued under each sequence number in `[0, next_seq)`.
    pub open spec fn issued(&self) -> Seq<Seq<u8>> {
        self.ever_spec().map_values(|e: ([u8; 8], [u8; 16])| e.0@)
    }

    pub closed spec fn next_seq_spec(&self) -> u64 {
        self.next_seq
    }

    pub closed spec fn max_sent_spec(&self) -> u64 {
        self.max_sent
    }

    pub fn max_sent(&self) -> (r: u64)
        ensures
            r == self.max_sent_spec(),
    {
        self.max_sent
    }

    pub closed spec fn pending_spec(&self) -> Seq<u64> {
        self.pending@
    }

    pub open spec fn is_active_spec(&self, cid: &[u8]) -> bool {
        local_has_cid(self.active_spec(), cid@)
    }

    /// The invariant, in terms of the accessors.
    pub proof fn lemma_wf(&self)
        requires
            self.wf(),
        ensures
            self.issued().len() == self.next_seq_spec(),
            // The token issued for a CID is the one a reset for it carries (stateless.rs).
            tokens_of_key(self.reset_key_spec(), self.ever_spec()),
            forall|i: int|
                0 <= i < self.active_spec().len() ==> (#[trigger] self.active_spec()[i]).2@ == rfc_reset_token(
                    self.reset_key_spec(),
                    self.active_spec()[i].1@,
                ),
            self.next_seq_spec() <= ISSUE_CAP_LIFETIME,
            self.max_sent_spec() < self.next_seq_spec(),
            forall|i: int, j: int|
                0 <= i < j < self.issued().len() ==> #[trigger] self.issued()[i]
                    != #[trigger] self.issued()[j],
            forall|i: int, j: int|
                0 <= i < j < self.ever_spec().len() ==> (#[trigger] self.ever_spec()[i]).1@ != (
                #[trigger] self.ever_spec()[j]).1@,
            self.active_spec().len() <= ISSUE_CAP_ACTIVE,
            forall|i: int|
                0 <= i < self.active_spec().len() ==> {
                    &&& (#[trigger] self.active_spec()[i]).0 < self.next_seq_spec()
                    &&& self.issued()[self.active_spec()[i].0 as int]
                        == self.active_spec()[i].1@
                },
            forall|i: int|
                0 <= i < self.pending_spec().len() ==> local_has_seq(
                    self.active_spec(),
                    #[trigger] self.pending_spec()[i],
                ),
            self.pending_spec().len() <= ISSUE_CAP_LIFETIME,
            local_sent_ok(self.active_spec(), self.pending_spec(), self.max_sent_spec(), self.sent_spec()),
            ids_in_step(self.sent_spec()),
    {
        reveal(tokens_of_key);
        assert forall|i: int| 0 <= i < self.active_spec().len() implies (#[trigger] self.active_spec()[i]).2@
            == rfc_reset_token(self.reset_key_spec(), self.active_spec()[i].1@) by {
            assert(self.ever@[self.active@[i].0 as int] == (self.active@[i].1, self.active@[i].2));
        }
        reveal(local_steps_ok);
        assert forall|i: int, j: int| 0 <= i < j < self.issued().len() implies #[trigger] self.issued()[i]
            != #[trigger] self.issued()[j] by {
            assert(self.ever@[i].0@ != self.ever@[j].0@);
        }
        lemma_distinct_below(self.pending@, self.next_seq, self.active@);
    }

    /// Every ID issued but the handshake's was sent, or its NEW_CONNECTION_ID is owed.
    pub proof fn lemma_issued_owed(&self)
        requires
            self.wf(),
        ensures
            forall|s: u64| 1 <= s < self.issued().len() ==> #[trigger] self.pending_spec().contains(s) || self.sent_spec().contains((s, self.issued()[s as int])),
    {
        reveal(local_steps_ok);
        assert forall|s: u64| 1 <= s < self.issued().len() implies #[trigger] self.pending_spec().contains(s) || self.sent_spec().contains(
            (s, self.issued()[s as int])) by {
            if s <= self.max_sent {
                assert(sent_no(self.ever@, self.sent@, s));
            }
        }
    }

    /// The ID that a NEW_CONNECTION_ID frame sent gave is the one issued under its number.
    pub proof fn lemma_sent_issued(&self, s: u64, c: Seq<u8>)
        requires
            self.wf(),
            self.sent_spec().contains((s, c)),
        ensures
            1 <= s < self.issued().len(),
            self.issued()[s as int] == c,
    {
        reveal(local_steps_ok);
        lemma_step_one(self.sent@, s, c, c);
        assert(sent_no(self.ever@, self.sent@, s));
        lemma_step_one(self.sent@, s, c, self.ever@[s as int].0@);
    }

    /// With no NEW_CONNECTION_ID frame waiting, every ID issued has been sent; and those in use are in the order of their numbers.
    pub proof fn lemma_all_sent(&self)
        requires
            self.wf(),
            self.pending_spec().len() == 0,
        ensures
            self.ever_spec().len() == self.issued().len(),
            forall|s: u64| 1 <= s < self.issued().len() ==> #[trigger] self.sent_spec().contains((s, self.issued()[s as int])),
            forall|i: int, j: int| 0 <= i < j < self.active_spec().len() ==> (#[trigger] self.active_spec()[i]).0 < (#[trigger] self.active_spec()[j]).0,
    {
        reveal(local_steps_ok);
        self.lemma_wf();
        assert forall|s: u64| 1 <= s < self.issued().len() implies #[trigger] self.sent_spec().contains((s, self.issued()[s as int])) by {
            if s > self.max_sent {
                assert(self.pending@.contains(s));
            }
            assert(sent_no(self.ever@, self.sent@, s));
        }
    }

    /// An ID issued and in use still is in the list of those in use.
    pub proof fn lemma_id_held(&self, s: u64)
        requires
            self.wf(),
            s < self.issued().len(),
            !id_ended(*self, s),
        ensures
            local_has_cid(self.active_spec(), self.issued()[s as int]),
    {
        let i = choose|i: int| 0 <= i < self.active@.len() && (#[trigger] self.active@[i]).0 == s;
        assert(self.active_spec()[i].1@ == self.issued()[s as int]);
    }

    /// An active entry with the CID of number `s` is that number's: no CID was issued twice.
    pub proof fn lemma_active_number(&self, e: LocalEntry, s: u64)
        requires
            self.wf(),
            self.active_spec().contains(e),
            s < self.issued().len(),
            e.1@ == self.issued()[s as int],
        ensures
            e.0 == s,
    {
        let i = choose|i: int| 0 <= i < self.active@.len() && self.active@[i] == e;
        let n = self.active@[i].0;
        assert(self.ever@[n as int] == (e.1, e.2));
        assert(self.ever@[s as int].0@ == e.1@);
    }

    /// An active entry holds the CID issued under its sequence number.
    pub proof fn lemma_active_drawn(&self)
        requires
            self.wf(),
        ensures
            forall|i: int| 0 <= i < self.active_spec().len() ==> (#[trigger] self.active_spec()[i]).0 < self.issued().len()
                && self.issued()[self.active_spec()[i].0 as int] == self.active_spec()[i].1@,
    {
    }

    /// The CID of the handshake, `cid0`, with its token under the server's static key `key`; and the token's cost. The
    /// key goes straight into the field that is wiped on drop, through no array of its own.
    pub fn new(cid0: [u8; 8], key: &[u8]) -> (o: (LocalCids, [u8; 16], Ghost<nat>))
        requires
            key@.len() == 16,
        ensures
            ({
                let r = o.0;
                &&& r.wf()
                &&& r.reset_key_spec() == key@
                &&& r.active_spec() == seq![(0u64, cid0, o.1)]
                &&& r.issued() == seq![cid0@]
                &&& r.ever_spec() == seq![(cid0, o.1)]
                &&& r.next_seq_spec() == 1
                &&& r.max_sent_spec() == 0
                &&& r.pending_spec().len() == 0
                &&& r.sent_spec().len() == 0
            }),
            // The `stateless_reset_token` transport parameter's.
            o.1@ == rfc_reset_token(key@, cid0@),
            o.2@ <= TOKEN_WORK,
    {
        let mut r = LocalCids {
            active: CapVec::new(ISSUE_CAP_ACTIVE as usize),
            ever: CapVec::new(ISSUE_CAP_LIFETIME),
            next_seq: 1,
            max_sent: 0,
            pending: SmallQ::new(ISSUE_CAP_LIFETIME + 1),
            sent: Ghost(Seq::empty()),
            key: [0u8; 16],
        };
        r.key.copy_from_slice(key);
        let (token0, w) = reset_token(&r.key, cid0.as_slice());
        r.active.push((0u64, cid0, token0));
        r.ever.push((cid0, token0));
        proof {
            reveal(tokens_of_key);
            reveal(local_sent_ok);
            reveal(local_steps_ok);
        }
        assert(r.active@ =~= seq![(0u64, cid0, token0)]);
        assert(r.issued() =~= seq![cid0@]);
        (r, token0, w)
    }

    /// Whether `cid` or `token` was ever issued.
    fn ever_has(&self, cid: &[u8; 8], token: &[u8; 16], Tracked(bud): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.ever.wf(),
            old(bud).n() >= self.ever@.len(),
        ensures
            final(bud).asked() <= old(bud).asked(),
            old(bud).n() - final(bud).n() <= self.ever@.len(),
            r == (ever_has_cid(self.ever@, cid@) || ever_has_token(self.ever@, token@)),
    {
        let mut i: usize = 0;
        while i < self.ever.len()
            invariant
                bud.asked() <= old(bud).asked(),
                self.ever.wf(),
                i <= self.ever@.len(),
                forall|j: int|
                    0 <= j < i ==> (#[trigger] self.ever@[j]).0@ != cid@ && self.ever@[j].1@
                        != token@,
                old(bud).n() >= self.ever@.len(),
                old(bud).n() - bud.n() == i,
            decreases self.ever@.len() - i,
        {
            tick(Tracked(bud), 1);
            let e = *self.ever.index(i);
            // The token in constant time: a compare that stops early tells how much of it is right.
            if eq_bytes(e.0.as_slice(), cid.as_slice()) || ct_eq_token(token, e.1.as_slice()) {
                assert(self.ever@[i as int] == e);
                return true;
            }
            i += 1;
        }
        false
    }

    /// The index of the active entry with sequence number `s`.
    fn find_seq(&self, s: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: Option<usize>)
        requires
            self.active.wf(),
            old(bud).n() >= self.active@.len(),
        ensures
            final(bud).asked() <= old(bud).asked(),
            old(bud).n() - final(bud).n() <= self.active@.len(),
            r matches Some(i) ==> i < self.active@.len() && self.active@[i as int].0 == s,
            r is None ==> !local_has_seq(self.active@, s),
    {
        let mut i: usize = 0;
        while i < self.active.len()
            invariant
                bud.asked() <= old(bud).asked(),
                self.active.wf(),
                i <= self.active@.len(),
                forall|j: int| 0 <= j < i ==> (#[trigger] self.active@[j]).0 != s,
                old(bud).n() >= self.active@.len(),
                old(bud).n() - bud.n() == i,
            decreases self.active@.len() - i,
        {
            tick(Tracked(bud), 1);
            if self.active.index(i).0 == s {
                return Some(i);
            }
            i += 1;
        }
        None
    }

    /// The index of the active entry with CID `cid`.
    fn find_cid(&self, cid: &[u8], Tracked(bud): Tracked<&mut Budget>) -> (r: Option<usize>)
        requires
            self.active.wf(),
            old(bud).n() >= self.active@.len(),
        ensures
            final(bud).asked() <= old(bud).asked(),
            old(bud).n() - final(bud).n() <= self.active@.len(),
            r matches Some(i) ==> i < self.active@.len() && self.active@[i as int].1@ == cid@,
            r is None ==> !local_has_cid(self.active@, cid@),
    {
        let mut i: usize = 0;
        while i < self.active.len()
            invariant
                bud.asked() <= old(bud).asked(),
                self.active.wf(),
                i <= self.active@.len(),
                forall|j: int| 0 <= j < i ==> (#[trigger] self.active@[j]).1@ != cid@,
                old(bud).n() >= self.active@.len(),
                old(bud).n() - bud.n() == i,
            decreases self.active@.len() - i,
        {
            tick(Tracked(bud), 1);
            if eq_bytes(self.active.index(i).1.as_slice(), cid) {
                return Some(i);
            }
            i += 1;
        }
        None
    }

    /// `issue`'s end: `n` is `o` with one more ID, active and owed (its own lemma: inline its cost ranged from 2M to 6.8M over the
    /// seeds).
    #[verifier::spinoff_prover]
    proof fn lemma_issued(o: LocalCids, n: LocalCids, cid: [u8; 8], token: [u8; 16])
        requires
            o.wf(),
            o.active@.len() < ISSUE_CAP_ACTIVE,
            o.ever@.len() < ISSUE_CAP_LIFETIME,
            !ever_has_cid(o.ever@, cid@),
            !ever_has_token(o.ever@, token@),
            token@ == rfc_reset_token(o.key@, cid@),
            n.active.wf() && n.active.cap() == ISSUE_CAP_ACTIVE,
            n.ever.wf() && n.ever.cap() == ISSUE_CAP_LIFETIME,
            n.active@ == o.active@.push((o.next_seq, cid, token)),
            n.ever@ == o.ever@.push((cid, token)),
            n.pending@ == o.pending@.push(o.next_seq),
            n.pending.wf(),
            n.pending.cap_spec() == ISSUE_CAP_LIFETIME + 1,
            n.next_seq == o.next_seq + 1,
            n.max_sent == o.max_sent,
            n.sent == o.sent,
            n.key == o.key,
        ensures
            n.wf(),
    {
        let (a0, e0, p0, seq) = (o.active@, o.ever@, o.pending@, o.next_seq);
        reveal(tokens_of_key);
        assert forall|i: int, j: int| 0 <= i < j < n.ever@.len() implies (
        #[trigger] n.ever@[i]).0@ != (#[trigger] n.ever@[j]).0@ && n.ever@[i].1@
            != n.ever@[j].1@ by {
            if j == e0.len() {
                assert(n.ever@[i] == e0[i]);
            }
        }
        assert forall|i: int| 0 <= i < n.active@.len() implies {
            &&& (#[trigger] n.active@[i]).0 < n.next_seq
            &&& n.ever@[n.active@[i].0 as int] == (n.active@[i].1, n.active@[i].2)
        } by {
            if i < a0.len() {
                assert(n.active@[i] == a0[i]);
            }
        }
        assert forall|i: int| 0 <= i < n.pending@.len() implies local_has_seq(
            n.active@,
            #[trigger] n.pending@[i],
        ) by {
            if i < p0.len() {
                let w = choose|w: int| 0 <= w < a0.len() && (#[trigger] a0[w]).0 == p0[i];
                assert(n.active@[w] == a0[w]);
            } else {
                assert(n.active@[a0.len() as int].0 == seq);
            }
        }
        assert forall|i: int| 0 <= i < p0.len() implies #[trigger] p0[i] != seq by {
            let w = choose|w: int| 0 <= w < a0.len() && (#[trigger] a0[w]).0 == p0[i];
        }
        assert(n.pending@.no_duplicates()) by {
            assert forall|i: int, j: int|
                0 <= i < n.pending@.len() && 0 <= j < n.pending@.len() && i
                    != j implies n.pending@[i] != n.pending@[j] by {
                if i < p0.len() && j < p0.len() {
                    assert(p0[i] != p0[j]);
                } else if i < p0.len() {
                    assert(p0[i] != seq);
                } else {
                    assert(p0[j] != seq);
                }
            }
        }
        assert(local_sent_ok(n.active@, n.pending@, n.max_sent, n.sent@)) by {
            reveal(local_sent_ok);
            assert forall|i: int| 0 <= i < n.active@.len() && (#[trigger] n.active@[i]).0 > n.max_sent implies n.pending@.contains(n.active@[i].0) by {
                if i < a0.len() {
                    let w = choose|w: int| 0 <= w < p0.len() && p0[w] == a0[i].0;
                    assert(n.pending@[w] == a0[i].0);
                } else {
                    assert(n.pending@[p0.len() as int] == seq);
                }
            }
            assert forall|i: int, j: int| 0 <= i < j < n.pending@.len() && #[trigger] n.pending@[j] > n.max_sent implies #[trigger] n.pending@[i] < n.pending@[j] by {
                assert(local_has_seq(a0, p0[i]));
            }
        }
        assert forall|s: u64| #[trigger] p0.contains(s) implies n.pending@.contains(s) by {
            let w = choose|w: int| 0 <= w < p0.len() && p0[w] == s;
            assert(n.pending@[w] == s);
        }
        assert(n.pending@[p0.len() as int] == seq);
        assert(n.ever@.take(e0.len() as int) =~= e0);
        lemma_steps_kept(p0, n.pending@, e0, n.ever@, n.max_sent, n.sent@);
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-5.1
    //# Connection IDs MUST NOT contain any information that can be used by
    //# an external observer (that is, one that does not cooperate with the
    //# issuer) to correlate them with other connection IDs for the same
    //# connection.
    //
    //= https://www.rfc-editor.org/rfc/rfc9000#section-5.1
    //# As a trivial example, this means the same connection ID
    //# MUST NOT be issued more than once on the same connection.
    //
    //= https://www.rfc-editor.org/rfc/rfc9000#section-10.3.2
    //# The stateless reset token MUST be difficult to guess.
    //
    //= https://www.rfc-editor.org/rfc/rfc9000#section-10.3.2
    //# The same stateless reset token MUST NOT be used for multiple
    //# connection IDs.
    //
    //= https://www.rfc-editor.org/rfc/rfc9000#section-5.1.1
    //# The sequence number on
    //# each newly issued connection ID MUST increase by 1.
    //
    //= https://www.rfc-editor.org/rfc/rfc9000#section-5.1.1
    //# An endpoint MUST NOT
    //# provide more connection IDs than the peer's limit.
    /// Issues CID `rand[0..8]` (fresh shell randomness, so it carries no information about the
    /// other CIDs) with its reset token (a MAC of it under the server's secret key, so nobody else
    /// can make it) under the next sequence number, and queues its NEW_CONNECTION_ID frame. Refused when it would make more active CIDs than
    /// `min(peer_limit, ISSUE_CAP_ACTIVE)` (seq 0 included), when the lifetime cap is reached,
    /// or when the CID or the token was issued before (the caller retries with new randomness).
    pub fn issue(&mut self, rand: &[u8], peer_limit: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: bool)
        requires
            old(self).wf(),
            old(bud).n() >= c_lc_issue(),
            rand@.len() >= 8,
        ensures
            final(bud).asked() <= old(bud).asked(),
            final(self).wf(),
            old(bud).n() - final(bud).n() <= c_lc_issue(),
            r == (old(self).active_spec().len() < peer_limit && old(self).active_spec().len()
                < ISSUE_CAP_ACTIVE && old(self).ever_spec().len() < ISSUE_CAP_LIFETIME
                && !ever_has_cid(old(self).ever_spec(), rand@.subrange(0, 8)) && !ever_has_token(
                old(self).ever_spec(),
                rfc_reset_token(old(self).reset_key_spec(), rand@.subrange(0, 8)),
            )),
            final(self).reset_key_spec() == old(self).reset_key_spec(),
            r ==> {
                &&& final(self).active_spec().len() == old(self).active_spec().len() + 1
                &&& final(self).active_spec().drop_last() == old(self).active_spec()
                &&& final(self).active_spec().last().0 == old(self).next_seq_spec()
                &&& final(self).active_spec().last().1@ == rand@.subrange(0, 8)
                &&& final(self).active_spec().last().2@ == rfc_reset_token(old(self).reset_key_spec(), rand@.subrange(0, 8))
                &&& final(self).issued() == old(self).issued().push(rand@.subrange(0, 8))
                &&& final(self).next_seq_spec() == old(self).next_seq_spec() + 1
                &&& final(self).pending_spec() == old(self).pending_spec().push(
                    old(self).next_seq_spec(),
                )
                &&& final(self).max_sent_spec() == old(self).max_sent_spec()
                &&& final(self).ever_spec().len() == old(self).ever_spec().len() + 1
                &&& final(self).ever_spec().drop_last() == old(self).ever_spec()
            },
            r ==> final(self).active_spec().len() <= peer_limit,
            !r ==> *final(self) == *old(self),
            final(self).sent_spec() == old(self).sent_spec(),
    {
        let n = self.active.len();
        if n as u64 >= peer_limit || n as u64 >= ISSUE_CAP_ACTIVE || self.ever.len()
            >= ISSUE_CAP_LIFETIME {
            return false;
        }
        let mut cid = [0u8; 8];
        cid.copy_from_slice(slice_subrange(rand, 0, 8));
        assert(cid@ == rand@.subrange(0, 8));
        let (token, _w) = reset_token(&self.key, cid.as_slice());
        tick(Tracked(bud), TOKEN_WORK as u64);
        if self.ever_has(&cid, &token, Tracked(bud)) {
            return false;
        }
        proof {
            self.lemma_wf();
        }
        let ghost a0 = self.active@;
        let seq = self.next_seq;
        tick(Tracked(bud), 3);
        self.active.push((seq, cid, token));
        self.ever.push((cid, token));
        self.pending.push(seq);
        self.next_seq = seq + 1;
        proof {
            Self::lemma_issued(*old(self), *self, cid, token);
            assert(self.active@.drop_last() =~= a0);
            assert(self.issued() =~= old(self).issued().push(rand@.subrange(0, 8)));
        }
        true
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-19.15
    //= type=exception
    //= reason=Our connection IDs are 8 bytes (LOCAL_CID_LEN); we never use zero-length connection IDs.
    //# An endpoint MUST NOT send this frame if it currently requires that
    //# its peer send packets with a zero-length Destination Connection ID.
    /// The NEW_CONNECTION_ID frame owed for the first pending sequence number (Retire Prior
    /// To 0: we never ask the peer to retire).
    pub fn pending_frame(&self, Tracked(bud): Tracked<&mut Budget>) -> (r: Option<Frame>)
        requires
            self.wf(),
            old(bud).n() >= c_lc_find(),
        ensures
            final(bud).asked() <= old(bud).asked() + m_cid(),
            old(bud).n() - final(bud).n() <= c_lc_find(),
            (r is None) == (self.pending_spec().len() == 0),
            r matches Some(f) ==> {
                &&& frame_wf(f@)
                &&& exists|i: int|
                    0 <= i < self.active_spec().len() && (#[trigger] self.active_spec()[i]).0
                        == self.pending_spec()[0] && f@ == (SpecFrame::NewConnectionId {
                        seq: self.active_spec()[i].0,
                        retire_prior_to: 0,
                        cid: self.active_spec()[i].1@,
                        reset_token: self.active_spec()[i].2@,
                    })
            },
    {
        if self.pending.len() == 0 {
            return None;
        }
        let s = *self.pending.get(0);
        match self.find_seq(s, Tracked(bud)) {
            Some(i) => {
                let e = *self.active.index(i);
                assert(e.0 < ISSUE_CAP_LIFETIME);
                assert(e.1@.len() == 8 && e.2@.len() == 16);
                assert(self.active_spec()[i as int].0 == self.pending_spec()[0]);
                Some(
                    Frame::NewConnectionId {
                        seq: e.0,
                        retire_prior_to: 0,
                        cid: byteq::room::copy_in(e.1.as_slice(), Tracked(Budget::room(bud, m_cid()))),
                        reset_token: e.2,
                    },
                )
            },
            None => {
                proof {
                    assert(local_has_seq(self.active@, self.pending@[0]));
                }
                None
            },
        }
    }

    /// The frame from `pending_frame` was put in a packet: dequeue it and record it as sent.
    pub fn commit_pending(&mut self)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            old(self).pending_spec().len() == 0 ==> *final(self) == *old(self),
            old(self).pending_spec().len() > 0 ==> {
                &&& final(self).pending_spec() == old(self).pending_spec().drop_first()
                &&& final(self).max_sent_spec() == if old(self).pending_spec()[0] > old(self).max_sent_spec() {
                    old(self).pending_spec()[0]
                } else {
                    old(self).max_sent_spec()
                }
            },
            final(self).active_spec() == old(self).active_spec(),
            final(self).reset_key_spec() == old(self).reset_key_spec(),
            final(self).ever_spec() == old(self).ever_spec(),
            final(self).next_seq_spec() == old(self).next_seq_spec(),
            final(self).sent_spec() == if old(self).pending_spec().len() > 0 {
                old(self).sent_spec().push((old(self).pending_spec()[0], old(self).issued()[old(self).pending_spec()[0] as int]))
            } else {
                old(self).sent_spec()
            },
    {
        if self.pending.len() == 0 {
            return;
        }
        let ghost p0 = self.pending@;
        let s = self.pending.pop_front();
        proof {
            assert(local_has_seq(self.active@, p0[0]));
            assert(self.pending@ =~= p0.drop_first());
            assert forall|i: int| 0 <= i < self.pending@.len() implies local_has_seq(
                self.active@,
                #[trigger] self.pending@[i],
            ) by {
                assert(self.pending@[i] == p0[i + 1]);
            }
            assert forall|i: int, j: int|
                0 <= i < self.pending@.len() && 0 <= j < self.pending@.len() && i
                    != j implies self.pending@[i] != self.pending@[j] by {
                assert(p0[i + 1] != p0[j + 1]);
            }
        }
        let ghost (t0, m0) = (self.sent@, self.max_sent);
        if s > self.max_sent {
            self.max_sent = s;
        }
        self.sent = Ghost(t0.push((s, self.ever@[s as int].0@)));
        proof {
            lemma_sent_next(self.active@, p0, m0, t0, self.ever@[s as int].0@);
            assert(p0.contains(s));
            assert(forall|i: int, j: int| 0 <= i < j < p0.len() && #[trigger] p0[j] > m0 ==> #[trigger] p0[i] < p0[j]) by {
                reveal(local_sent_ok);
            }
            lemma_steps_next(p0, self.ever@, m0, t0);
        }
    }

    /// A packet carrying the NEW_CONNECTION_ID frame for `seq` was lost: owe it again if the
    /// CID is still active and the frame is not already owed. Seq 0 travels in the handshake,
    /// never in a NEW_CONNECTION_ID frame.
    pub fn on_frame_lost(&mut self, seq: u64, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(bud).n() >= c_lc_lost(),
        ensures
            final(bud).asked() <= old(bud).asked(),
            old(bud).n() - final(bud).n() <= c_lc_lost(),
            final(self).wf(),
            final(self).pending_spec() == if seq != 0 && local_has_seq(
                old(self).active_spec(),
                seq,
            ) && !old(self).pending_spec().contains(seq) {
                old(self).pending_spec().push(seq)
            } else {
                old(self).pending_spec()
            },
            final(self).active_spec() == old(self).active_spec(),
            final(self).reset_key_spec() == old(self).reset_key_spec(),
            final(self).ever_spec() == old(self).ever_spec(),
            final(self).next_seq_spec() == old(self).next_seq_spec(),
            final(self).max_sent_spec() == old(self).max_sent_spec(),
            final(self).sent_spec() == old(self).sent_spec(),
    {
        if seq == 0 {
            return;
        }
        proof {
            self.lemma_wf();
        }
        if self.find_seq(seq, Tracked(bud)).is_none() || contains_q(&self.pending, seq, Tracked(bud)) {
            return;
        }
        let ghost p0 = self.pending@;
        proof {
            self.lemma_wf();
        }
        tick(Tracked(bud), 1);
        self.pending.push(seq);
        proof {
            assert forall|s: u64| #[trigger] p0.contains(s) implies self.pending@.contains(s) by {
                let w = choose|w: int| 0 <= w < p0.len() && p0[w] == s;
                assert(self.pending@[w] == s);
            }
            assert(self.ever@.take(self.ever@.len() as int) =~= self.ever@);
            lemma_steps_kept(p0, self.pending@, self.ever@, self.ever@, self.max_sent, self.sent@);
            assert(local_sent_ok(self.active@, self.pending@, self.max_sent, self.sent@)) by {
                reveal(local_sent_ok);
                // Owed no longer, so it was sent.
                assert(seq <= self.max_sent) by {
                    let w = choose|w: int| 0 <= w < self.active@.len() && (#[trigger] self.active@[w]).0 == seq;
                    assert(self.active@[w].0 > self.max_sent ==> p0.contains(seq));
                }
                assert forall|i: int| 0 <= i < self.active@.len() && (#[trigger] self.active@[i]).0 > self.max_sent implies self.pending@.contains(self.active@[i].0) by {
                    let w = choose|w: int| 0 <= w < p0.len() && p0[w] == self.active@[i].0;
                    assert(self.pending@[w] == self.active@[i].0);
                }
                assert forall|i: int, j: int| 0 <= i < j < self.pending@.len() && #[trigger] self.pending@[j] > self.max_sent implies #[trigger] self.pending@[i] < self.pending@[j] by {
                    assert(p0[i] < p0[j]);
                }
            }
            assert forall|i: int| 0 <= i < self.pending@.len() implies local_has_seq(
                self.active@,
                #[trigger] self.pending@[i],
            ) by {
                if i < p0.len() {
                    assert(self.pending@[i] == p0[i]);
                }
            }
            assert forall|i: int, j: int|
                0 <= i < self.pending@.len() && 0 <= j < self.pending@.len() && i
                    != j implies self.pending@[i] != self.pending@[j] by {
                if i < p0.len() && j < p0.len() {
                    assert(p0[i] != p0[j]);
                } else if i < p0.len() {
                    assert(p0.contains(p0[i]));
                } else if j < p0.len() {
                    assert(p0.contains(p0[j]));
                }
            }
        }
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-19.16
    //# Receipt of a RETIRE_CONNECTION_ID frame containing a sequence number
    //# greater than any previously sent to the peer MUST be treated as a
    //# connection error of type PROTOCOL_VIOLATION.
    //
    //= https://www.rfc-editor.org/rfc/rfc9000#section-19.16
    //# The sequence number specified in a RETIRE_CONNECTION_ID frame MUST
    //# NOT refer to the Destination Connection ID field of the packet in
    //# which the frame is contained.
    //
    //= https://www.rfc-editor.org/rfc/rfc9000#section-19.16
    //= type=exception
    //= reason=Our connection IDs are 8 bytes (LOCAL_CID_LEN); we never use zero-length connection IDs.
    //# An endpoint that provides a zero-
    //# length connection ID MUST treat receipt of a RETIRE_CONNECTION_ID
    //# frame as a connection error of type PROTOCOL_VIOLATION.
    /// RETIRE_CONNECTION_ID(`seq`) arrived in a packet whose Destination Connection ID is
    /// `packet_dcid`. A sequence number above every one sent, or one naming `packet_dcid`
    /// itself, is PROTOCOL_VIOLATION. Otherwise an active CID is retired and returned (the
    /// caller unroutes it and may issue a replacement); retiring twice is harmless.
    pub fn on_retire(&mut self, seq: u64, packet_dcid: &[u8], Tracked(bud): Tracked<&mut Budget>) -> (r: Result<Option<[u8; 8]>, u64>)
        requires
            old(self).wf(),
            old(bud).n() >= c_lc_retire(),
        ensures
            final(bud).asked() <= old(bud).asked(),
            old(bud).n() - final(bud).n() <= c_lc_retire(),
            final(self).wf(),
            (r == Err::<Option<[u8; 8]>, u64>(PROTOCOL_VIOLATION)) <==> (seq > old(self).max_sent_spec() || exists|i: int|
                0 <= i < old(self).active_spec().len() && (#[trigger] old(self).active_spec()[i]).0
                    == seq && old(self).active_spec()[i].1@ == packet_dcid@),
            r is Err ==> r == Err::<Option<[u8; 8]>, u64>(PROTOCOL_VIOLATION) && *final(self)
                == *old(self),
            // Rule 5, both ways.
            r matches Err(e) ==> allowed_retire_cid_err(old(self).max_sent_spec(), old(self).active_spec(), seq, packet_dcid@, e),
            forall|e: u64| #[trigger] allowed_retire_cid_err(old(self).max_sent_spec(), old(self).active_spec(), seq, packet_dcid@, e)
                ==> r == Err::<Option<[u8; 8]>, u64>(e),
            r matches Ok(Some(c)) ==> exists|i: int|
                0 <= i < old(self).active_spec().len() && (#[trigger] old(self).active_spec()[i]).0
                    == seq && old(self).active_spec()[i].1 == c && final(self).active_spec()
                    == old(self).active_spec().remove(i),
            r matches Ok(None) ==> !local_has_seq(old(self).active_spec(), seq) && *final(self)
                == *old(self),
            r is Ok ==> !local_has_seq(final(self).active_spec(), seq),
            r is Ok ==> forall|x: u64|
                #[trigger] final(self).pending_spec().contains(x) <==> old(self).pending_spec().contains(x) && x != seq,
            final(self).reset_key_spec() == old(self).reset_key_spec(),
            final(self).ever_spec() == old(self).ever_spec(),
            final(self).next_seq_spec() == old(self).next_seq_spec(),
            final(self).max_sent_spec() == old(self).max_sent_spec(),
            final(self).sent_spec() == old(self).sent_spec(),
    {
        if seq > self.max_sent {
            return Err(PROTOCOL_VIOLATION);
        }
        proof {
            self.lemma_wf();
        }
        let i = match self.find_seq(seq, Tracked(bud)) {
            Some(i) => i,
            None => {
                proof {
                    assert forall|x: u64| #[trigger]
                        self.pending@.contains(x) implies x != seq by {
                        let k = choose|k: int| 0 <= k < self.pending@.len() && self.pending@[k] == x;
                        assert(local_has_seq(self.active@, self.pending@[k]));
                    }
                }
                return Ok(None);
            },
        };
        if eq_bytes(self.active.index(i).1.as_slice(), packet_dcid) {
            assert(self.active_spec()[i as int].0 == seq);
            return Err(PROTOCOL_VIOLATION);
        }
        proof {
            assert forall|j: int|
                0 <= j < self.active@.len() && (#[trigger] self.active@[j]).0 == seq implies j
                == i by {
                if j < i {
                    assert(self.active@[j].0 < self.active@[i as int].0);
                } else if j > i {
                    assert(self.active@[i as int].0 < self.active@[j].0);
                }
            }
        }
        let ghost a0 = self.active@;
        let ghost p0 = self.pending@;
        let e = self.active.remove_b(i, Tracked(bud));
        proof {
            lemma_retired_pending(a0, p0, i as int);
        }
        self.unpend(seq, Tracked(bud));
        proof {
            Self::lemma_retired(*old(self), *self, i as int);
            assert(old(self).active_spec()[i as int].0 == seq);
            assert(old(self).active_spec()[i as int].1 == e.1);
            assert(self.active_spec() == old(self).active_spec().remove(i as int));
        }
        Ok(Some(e.1))
    }

    /// `on_retire`'s end: `n` is `o` with entry `i` removed and its number owed no longer (its own lemma: inline it ran away
    /// under one seed).
    proof fn lemma_retired(o: LocalCids, n: LocalCids, i: int)
        requires
            o.wf(),
            0 <= i < o.active@.len(),
            o.active@[i].0 <= o.max_sent,
            n.active.wf() && n.active.cap() == ISSUE_CAP_ACTIVE,
            n.active@ == o.active@.remove(i),
            n.ever == o.ever,
            n.key == o.key,
            n.next_seq == o.next_seq,
            n.max_sent == o.max_sent,
            n.sent == o.sent,
            n.pending.wf(),
            n.pending.cap_spec() == ISSUE_CAP_LIFETIME + 1,
            n.pending@.no_duplicates(),
            order_kept(o.pending@, n.pending@),
            forall|x: u64| #[trigger] n.pending@.contains(x) <==> o.pending@.contains(x) && x != o.active@[i].0,
            forall|k: int| 0 <= k < n.pending@.len() ==> local_has_seq(n.active@, #[trigger] n.pending@[k]),
        ensures
            n.wf(),
            !local_has_seq(n.active@, o.active@[i].0),
    {
        let (a0, p0) = (o.active@, o.pending@);
        lemma_remove_ascending(a0, i);
        assert forall|j: int| 0 <= j < a0.len() && j != i implies (#[trigger] a0[j]).0 != a0[i].0 by {
            if j < i {
                assert(a0[j].0 < a0[i].0);
            } else {
                assert(a0[i].0 < a0[j].0);
            }
        }
        lemma_sent_retired(a0, p0, n.pending@, n.max_sent, n.sent@, i);
        assert(n.ever@.take(n.ever@.len() as int) =~= n.ever@);
        lemma_steps_kept(p0, n.pending@, n.ever@, n.ever@, n.max_sent, n.sent@);
        assert forall|j: int| 0 <= j < n.active@.len() implies {
            &&& (#[trigger] n.active@[j]).0 < n.next_seq
            &&& n.ever@[n.active@[j].0 as int] == (n.active@[j].1, n.active@[j].2)
        } by {
            let jo = if j < i { j } else { j + 1 };
            assert(n.active@[j] == a0[jo]);
        }
    }

    /// Removes `seq` from `pending` (after `active.remove(i)` with `active[i].0 == seq`).
    fn unpend(&mut self, seq: u64, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(bud).n() >= 2 * old(self).pending@.len(),
            old(self).pending.wf(),
            old(self).pending.cap_spec() == ISSUE_CAP_LIFETIME + 1,
            old(self).pending@.no_duplicates(),
            forall|i: int|
                0 <= i < old(self).pending@.len() ==> (#[trigger] old(self).pending@[i]) == seq
                    || local_has_seq(old(self).active@, old(self).pending@[i]),
        ensures
            final(bud).asked() <= old(bud).asked(),
            old(bud).n() - final(bud).n() <= 2 * old(self).pending@.len(),
            final(self).pending.wf(),
            final(self).pending.cap_spec() == ISSUE_CAP_LIFETIME + 1,
            final(self).active == old(self).active,
            final(self).ever == old(self).ever,
            final(self).key == old(self).key,
            final(self).next_seq == old(self).next_seq,
            final(self).max_sent == old(self).max_sent,
            final(self).sent == old(self).sent,
            order_kept(old(self).pending@, final(self).pending@),
            final(self).pending@.no_duplicates(),
            forall|x: u64| #[trigger]
                final(self).pending@.contains(x) <==> old(self).pending@.contains(x) && x != seq,
            forall|i: int|
                0 <= i < final(self).pending@.len() ==> local_has_seq(
                    final(self).active@,
                    #[trigger] final(self).pending@[i],
                ),
    {
        proof {
            reveal(order_kept);
        }
        let ghost p0 = self.pending@;
        match index_of_q(&self.pending, seq, Tracked(bud)) {
            Some(k) => {
                let _ = self.pending.remove(k, Tracked(bud));
                proof {
                    assert forall|x: int, y: int| 0 <= x < y < self.pending@.len() implies pair_of(p0, #[trigger] self.pending@[x], #[trigger] self.pending@[y]) by {
                        let xo = if x < k { x } else { x + 1 };
                        let yo = if y < k { y } else { y + 1 };
                        assert(p0[xo] == self.pending@[x] && p0[yo] == self.pending@[y]);
                    }
                    assert forall|x: u64| #[trigger]
                        self.pending@.contains(x) <==> p0.contains(x) && x != seq by {
                        if self.pending@.contains(x) {
                            let m = choose|m: int| 0 <= m < self.pending@.len() && self.pending@[m] == x;
                            let mo = if m < k { m } else { m + 1 };
                            assert(p0[mo] == x);
                            assert(mo != k);
                        }
                        if p0.contains(x) && x != seq {
                            let m = choose|m: int| 0 <= m < p0.len() && p0[m] == x;
                            assert(m != k);
                            let mn = if m < k { m } else { m - 1 };
                            assert(self.pending@[mn] == x);
                        }
                    }
                    assert forall|i: int|
                        0 <= i < self.pending@.len() implies local_has_seq(
                        self.active@,
                        #[trigger] self.pending@[i],
                    ) by {
                        let io = if i < k { i } else { i + 1 };
                        assert(self.pending@[i] == p0[io]);
                        assert(p0[io] != p0[k as int]);
                    }
                    assert forall|i: int, j: int|
                        0 <= i < self.pending@.len() && 0 <= j < self.pending@.len() && i
                            != j implies self.pending@[i] != self.pending@[j] by {
                        let io = if i < k { i } else { i + 1 };
                        let jo = if j < k { j } else { j + 1 };
                        assert(p0[io] != p0[jo]);
                    }
                }
            },
            None => {
                proof {
                    assert forall|x: int, y: int| 0 <= x < y < self.pending@.len() implies pair_of(p0, #[trigger] self.pending@[x], #[trigger] self.pending@[y]) by {
                        assert(p0[x] == self.pending@[x] && p0[y] == self.pending@[y]);
                    }
                    assert forall|i: int|
                        0 <= i < self.pending@.len() implies local_has_seq(
                        self.active@,
                        #[trigger] self.pending@[i],
                    ) by {
                        assert(p0.contains(p0[i]));
                    }
                }
            },
        }
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-5.1.1
    //# When an endpoint issues a connection ID, it MUST accept packets that
    //# carry this connection ID for the duration of the connection or until
    //# its peer invalidates the connection ID via a RETIRE_CONNECTION_ID
    //# frame (Section 19.16).
    /// Whether `cid` is one of our active CIDs: packets carrying it are accepted (§5.1.1; the
    /// gate is wired in 3d2). An issued CID stays active until `on_retire` removes it.
    pub fn is_active(&self, cid: &[u8], Tracked(bud): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(bud).n() >= c_lc_find(),
        ensures
            final(bud).asked() <= old(bud).asked(),
            old(bud).n() - final(bud).n() <= c_lc_find(),
            r == self.is_active_spec(cid),
    {
        self.find_cid(cid, Tracked(bud)).is_some()
    }

    /// The sequence number of active CID `cid`.
    pub fn seq_of(&self, cid: &[u8], Tracked(bud): Tracked<&mut Budget>) -> (r: Option<u64>)
        requires
            self.wf(),
            old(bud).n() >= c_lc_find(),
        ensures
            final(bud).asked() <= old(bud).asked(),
            old(bud).n() - final(bud).n() <= c_lc_find(),
            r matches Some(s) ==> exists|i: int|
                0 <= i < self.active_spec().len() && (#[trigger] self.active_spec()[i]).0 == s
                    && self.active_spec()[i].1@ == cid@,
            r is None ==> !local_has_cid(self.active_spec(), cid@),
    {
        match self.find_cid(cid, Tracked(bud)) {
            Some(i) => {
                assert(self.active_spec()[i as int].1@ == cid@);
                Some(self.active.index(i).0)
            },
            None => None,
        }
    }

    pub fn active_len(&self) -> (r: usize)
        ensures
            r == self.active_spec().len(),
    {
        self.active.len()
    }

    /// The CIDs ever issued, seq 0 and those since retired among them.
    pub fn ever_len(&self) -> (r: usize)
        ensures
            r == self.ever_spec().len(),
    {
        self.ever.len()
    }
}

/// Removing one entry keeps the sequence numbers ascending and drops its sequence number.
proof fn lemma_remove_ascending(a: Seq<LocalEntry>, i: int)
    requires
        0 <= i < a.len(),
        forall|x: int, y: int| 0 <= x < y < a.len() ==> (#[trigger] a[x]).0 < (#[trigger] a[y]).0,
    ensures
        forall|x: int, y: int|
            0 <= x < y < a.remove(i).len() ==> (#[trigger] a.remove(i)[x]).0 < (#[trigger] a.remove(
                i,
            )[y]).0,
        !local_has_seq(a.remove(i), a[i].0),
        forall|j: int|
            0 <= j < a.remove(i).len() ==> #[trigger] a.remove(i)[j] == if j < i {
                a[j]
            } else {
                a[j + 1]
            },
{
    let r = a.remove(i);
    assert forall|x: int, y: int| 0 <= x < y < r.len() implies (#[trigger] r[x]).0 < (
    #[trigger] r[y]).0 by {
        let xo = if x < i { x } else { x + 1 };
        let yo = if y < i { y } else { y + 1 };
        assert(r[x] == a[xo] && r[y] == a[yo]);
    }
    if local_has_seq(r, a[i].0) {
        let j = choose|j: int| 0 <= j < r.len() && (#[trigger] r[j]).0 == a[i].0;
        let jo = if j < i { j } else { j + 1 };
        assert(r[j] == a[jo]);
    }
}

/// A duplicate-free list of active sequence numbers below `n` has at most `n` entries.
proof fn lemma_distinct_below(s: Seq<u64>, n: u64, a: Seq<LocalEntry>)
    requires
        s.no_duplicates(),
        forall|i: int| 0 <= i < s.len() ==> local_has_seq(a, #[trigger] s[i]),
        forall|i: int| 0 <= i < a.len() ==> (#[trigger] a[i]).0 < n,
        n <= ISSUE_CAP_LIFETIME,
    ensures
        s.len() <= ISSUE_CAP_LIFETIME,
{
    s.unique_seq_to_set();
    vstd::set_lib::range_set_properties::<u64>(0, n);
    assert forall|x: u64| s.to_set().contains(x) implies Set::<u64>::range(0, n).contains(x) by {
        let i = choose|i: int| 0 <= i < s.len() && s[i] == x;
        assert(local_has_seq(a, s[i]));
    }
    vstd::set_lib::lemma_len_subset(s.to_set(), Set::<u64>::range(0, n));
}

// =============================================================================
// The peer's connection IDs
// =============================================================================

/// One of the peer's active CIDs: (sequence number, CID, stateless reset token, given to a path of ours, sent with). The last
/// is what RFC 9000 §10.3.1 calls used, path by path (`sent_on`, a bit for each path slot; zero: nothing went under it): a path may
/// hold a CID for a while before anything goes to it, and a token counts for the addresses its ID was sent to.
/// Seq 0 (the peer's handshake Source Connection ID) has no token.
pub type PeerEntry = (u64, Vec<u8>, Option<[u8; 16]>, bool, u16);

/// The bit of path `p`'s slot (`api_spec::evict::path_slot`, of `MAX_PATHS` = 16).
pub open spec fn slot_bit(p: u64) -> u16 {
    1u16 << ((p % 16) as u16)
}

/// `n` is `o` with no entry marked as sent with on path `p`'s slot, and nothing else.
pub open spec fn slot_unmarked(o: Seq<PeerEntry>, n: Seq<PeerEntry>, p: u64) -> bool {
    &&& n.len() == o.len()
    &&& forall|i: int| 0 <= i < o.len() ==> #[trigger] n[i] == (o[i].0, o[i].1, o[i].2, o[i].3, o[i].4 & !slot_bit(p))
}

/// The mark `m` has it that a datagram went on path `p`'s slot.
pub open spec fn sent_on(m: u16, p: u64) -> bool {
    m & slot_bit(p) != 0
}

/// What dropping an entry frees past its slot: the CID's buffer.
pub open spec fn peer_entry_drop(e: PeerEntry) -> nat {
    let (_seq, _cid, _token, _used, _went) = e;
    1
}

pub open spec fn tok_is(o: Option<[u8; 16]>, t: Seq<u8>) -> bool {
    o matches Some(x) && x@ == t
}

/// Entry `x` is exactly NEW_CONNECTION_ID{s, c, t} (a repeat).
pub open spec fn same_at(x: PeerEntry, s: u64, c: Seq<u8>, t: Seq<u8>) -> bool {
    x.0 == s && x.1@ == c && tok_is(x.2, t)
}

/// Entry `x` contradicts NEW_CONNECTION_ID{s, c, t}: same sequence number with another CID or
/// token, or another sequence number with the same CID or token.
pub open spec fn clash_at(x: PeerEntry, s: u64, c: Seq<u8>, t: Seq<u8>) -> bool {
    if x.0 == s {
        !(x.1@ == c && tok_is(x.2, t))
    } else {
        x.1@ == c || tok_is(x.2, t)
    }
}

pub open spec fn peer_same(e: Seq<PeerEntry>, s: u64, c: Seq<u8>, t: Seq<u8>) -> bool {
    exists|i: int| 0 <= i < e.len() && same_at(#[trigger] e[i], s, c, t)
}

pub open spec fn peer_clash(e: Seq<PeerEntry>, s: u64, c: Seq<u8>, t: Seq<u8>) -> bool {
    exists|i: int| 0 <= i < e.len() && clash_at(#[trigger] e[i], s, c, t)
}

pub open spec fn peer_has_seq(e: Seq<PeerEntry>, s: u64) -> bool {
    exists|i: int| 0 <= i < e.len() && (#[trigger] e[i]).0 == s
}

pub open spec fn peer_has_cid(e: Seq<PeerEntry>, c: Seq<u8>) -> bool {
    exists|i: int| 0 <= i < e.len() && (#[trigger] e[i]).1@ == c
}

pub open spec fn peer_used(e: Seq<PeerEntry>, s: u64) -> bool {
    exists|i: int| 0 <= i < e.len() && (#[trigger] e[i]).0 == s && e[i].3
}

/// Some active CID we have sent a packet with carries reset token `t` (§10.3.1).
pub open spec fn reset_match(e: Seq<PeerEntry>, t: Seq<u8>) -> bool {
    exists|i: int| 0 <= i < e.len() && (#[trigger] e[i]).4 != 0 && tok_is(e[i].2, t)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.3.1
//# The endpoint
//# identifies a received datagram as a Stateless Reset by comparing the
//# last 16 bytes of the datagram with all stateless reset tokens
//# associated with the remote address on which the datagram was
//# received.
/// `t` is the token of an ID that a datagram went under on path `p`'s slot: the token counts for that path's address.
pub open spec fn reset_match_on(e: Seq<PeerEntry>, t: Seq<u8>, p: u64) -> bool {
    exists|i: int| 0 <= i < e.len() && sent_on((#[trigger] e[i]).4, p) && tok_is(e[i].2, t)
}

/// Such a token is one of an ID in use.
pub proof fn lemma_match_on_any(e: Seq<PeerEntry>, t: Seq<u8>, p: u64)
    requires
        reset_match_on(e, t, p),
    ensures
        reset_match(e, t),
{
    let i = choose|i: int| 0 <= i < e.len() && sent_on((#[trigger] e[i]).4, p) && tok_is(e[i].2, t);
    let (m, b) = (e[i].4, (p % 16) as u16);
    assert(m & (1u16 << b) != 0 ==> m != 0) by (bit_vector);
}

/// A connection's tokens and their marks (`PeerCids::token_marks`), a slot for each entry it can hold.
pub type TokenMarks = [Option<([u8; 16], u16)>; 8];

/// Slot `j` of `token_marks` after the first `n` entries.
pub open spec fn mark_at(e: Seq<PeerEntry>, j: int, n: int) -> Option<([u8; 16], u16)> {
    if 0 <= j < n && e[j].2 is Some {
        Some((e[j].2->0, e[j].4))
    } else {
        None
    }
}

/// Slot `i` of `m` holds the token `t` of an ID sent with on path `p`'s slot.
pub open spec fn marked_at(m: Seq<Option<([u8; 16], u16)>>, i: int, t: Seq<u8>, p: u64) -> bool {
    m[i] matches Some(x) && x.0@ == t && sent_on(x.1, p)
}

/// `m` says which token counts on which path, as the entries `e` do.
pub open spec fn marks_say(m: Seq<Option<([u8; 16], u16)>>, e: Seq<PeerEntry>) -> bool {
    &&& m.len() == 8
    &&& forall|t: Seq<u8>, p: u64| #[trigger] reset_match_on(e, t, p) <==> exists|i: int| 0 <= i < 8 && #[trigger] marked_at(m, i, t, p)
}

proof fn lemma_marks_say(m: Seq<Option<([u8; 16], u16)>>, e: Seq<PeerEntry>)
    requires
        m.len() == 8,
        e.len() <= 8,
        forall|j: int| 0 <= j < 8 ==> #[trigger] m[j] == mark_at(e, j, e.len() as int),
    ensures
        marks_say(m, e),
{
    assert forall|t: Seq<u8>, p: u64| #[trigger] reset_match_on(e, t, p) <==> exists|i: int| 0 <= i < 8 && #[trigger] marked_at(m, i, t, p) by {
        if reset_match_on(e, t, p) {
            let i = choose|i: int| 0 <= i < e.len() && sent_on((#[trigger] e[i]).4, p) && tok_is(e[i].2, t);
            assert(m[i] == mark_at(e, i, e.len() as int));
            assert(marked_at(m, i, t, p));
        }
        if exists|i: int| 0 <= i < 8 && #[trigger] marked_at(m, i, t, p) {
            let i = choose|i: int| 0 <= i < 8 && #[trigger] marked_at(m, i, t, p);
            assert(m[i] == mark_at(e, i, e.len() as int));
            assert(sent_on(e[i].4, p) && tok_is(e[i].2, t));
        }
    }
}

/// How many entries have a sequence number below `rpt`.
pub open spec fn count_below(e: Seq<PeerEntry>, rpt: u64) -> nat
    decreases e.len(),
{
    if e.len() == 0 {
        0
    } else {
        count_below(e.drop_last(), rpt) + if e.last().0 < rpt {
            1nat
        } else {
            0nat
        }
    }
}

/// What every successful `on_new_cid` that adds or re-raises `(seq, cid, tok)` guarantees:
/// the entry is present, every seq below an increased `rpt` is queued for retirement in
/// order, `current` moves only if it was retired (then to the lowest active seq), and the
/// used marks are kept on surviving entries and gained only by `current`.
pub open spec fn rpt_applied(
    old: PeerCids,
    new: PeerCids,
    seq: u64,
    cid: Seq<u8>,
    tok: Seq<u8>,
    rpt: u64,
) -> bool {
    &&& peer_same(new.entries(), seq, cid, tok)
    &&& new.retire_pending_spec() == old.retire_pending_spec() + seq_range(
        old.largest_rpt_spec(),
        rpt,
    )
    &&& new.retire_unacked_spec() == old.retire_unacked_spec()
    &&& peer_has_seq(new.entries(), old.current_spec()) ==> new.current_spec()
        == old.current_spec()
    &&& !peer_has_seq(new.entries(), old.current_spec()) ==> forall|s: u64|
        peer_has_seq(new.entries(), s) ==> new.current_spec() <= s
    &&& forall|s: u64| #[trigger]
        peer_used(new.entries(), s) ==> peer_used(old.entries(), s) || s == new.current_spec()
    &&& forall|s: u64|
        #![trigger peer_used(old.entries(), s)]
        #![trigger peer_used(new.entries(), s)]
        peer_used(old.entries(), s) && peer_has_seq(new.entries(), s) ==> peer_used(
            new.entries(),
            s,
        )
}

/// Each ID of `n` marked used and not current was so in `o`.
pub open spec fn marks_moved(o: PeerCids, n: PeerCids) -> bool {
    forall|j: int| 0 <= j < n.entries().len() && (#[trigger] n.entries()[j]).3 && n.entries()[j].0 != n.current_spec() ==> exists|i: int|
        0 <= i < o.entries().len() && (#[trigger] o.entries()[i]).1@ == n.entries()[j].1@ && o.entries()[i].3 && o.entries()[i].0 != o.current_spec()
}

/// A step that marks no ID used but the current one, and moves the current one only off an entry that goes.
pub proof fn lemma_marks_moved(o: PeerCids, n: PeerCids)
    requires
        entries_survive(o.entries(), n.entries()),
        forall|s: u64| #[trigger] peer_used(n.entries(), s) ==> peer_used(o.entries(), s) || s == n.current_spec(),
        peer_has_seq(n.entries(), o.current_spec()) ==> n.current_spec() == o.current_spec(),
    ensures
        marks_moved(o, n),
{
    let (e0, e1) = (o.entries(), n.entries());
    assert forall|j: int| 0 <= j < e1.len() && (#[trigger] e1[j]).3 && e1[j].0 != n.current_spec() implies exists|i: int|
        0 <= i < e0.len() && (#[trigger] e0[i]).1@ == e1[j].1@ && e0[i].3 && e0[i].0 != o.current_spec() by {
        let s = e1[j].0;
        assert(peer_used(e1, s));
        assert(peer_used(e0, s));
        let i = choose|i: int| 0 <= i < e0.len() && (#[trigger] e0[i]).0 == s && e0[i].3;
        assert(e0[i].1@ == e1[j].1@);
        if s == o.current_spec() {
            assert(peer_has_seq(e1, o.current_spec()));
        }
    }
}

/// An entry `on_new_cid` leaves: its sequence number keeps its CID and its used mark, and its CID
/// its sequence number.
pub open spec fn entries_survive(o: Seq<PeerEntry>, n: Seq<PeerEntry>) -> bool {
    forall|i: int, j: int|
        0 <= i < o.len() && 0 <= j < n.len() ==> {
            &&& (#[trigger] o[i]).0 == (#[trigger] n[j]).0 ==> n[j].1@ == o[i].1@ && (o[i].3 ==> n[j].3)
            &&& o[i].1@ == n[j].1@ ==> o[i].0 == n[j].0
        }
}

/// Every active CID is recorded under its sequence number.
#[verifier::opaque]
pub open spec fn entries_recv(e: Seq<PeerEntry>, rc: Map<u64, (Seq<u8>, Option<[u8; 16]>)>) -> bool {
    forall|i: int| 0 <= i < e.len() ==> rc.dom().contains((#[trigger] e[i]).0) && rc[e[i].0].0 == e[i].1@
}

/// `x` is an entry of `e` but for its used mark, which it keeps; it was sent with only if `e`'s was.
pub open spec fn entry_from(e: Seq<PeerEntry>, x: PeerEntry) -> bool {
    exists|i: int| 0 <= i < e.len() && (#[trigger] e[i]).0 == x.0 && e[i].1@ == x.1@ && (e[i].3 ==> x.3) && x.4 == e[i].4
}

/// The record only grows, and each entry is an old one or a sequence number never recorded before.
#[verifier::opaque]
pub open spec fn cids_step(
    e0: Seq<PeerEntry>,
    rc0: Map<u64, (Seq<u8>, Option<[u8; 16]>)>,
    e1: Seq<PeerEntry>,
    rc1: Map<u64, (Seq<u8>, Option<[u8; 16]>)>,
) -> bool {
    &&& forall|s: u64| #[trigger] rc0.dom().contains(s) ==> rc1.dom().contains(s) && rc1[s].0 == rc0[s].0
    &&& forall|j: int| 0 <= j < e1.len() ==> entry_from(e0, #[trigger] e1[j]) || !rc0.dom().contains(e1[j].0) && e1[j].4 == 0
}

/// The sequence numbers `a, a + 1, ..., b - 1` (empty when `b <= a`).
pub open spec fn seq_range(a: u64, b: u64) -> Seq<u64> {
    Seq::new(
        if b > a {
            (b - a) as nat
        } else {
            0nat
        },
        |i: int| (a + i) as u64,
    )
}

/// Sequence numbers strictly ascending.
pub open spec fn peer_sorted(e: Seq<PeerEntry>) -> bool {
    forall|i: int, j: int| 0 <= i < j < e.len() ==> (#[trigger] e[i]).0 < (#[trigger] e[j]).0
}

/// No two entries share a CID or a reset token.
pub open spec fn peer_distinct(e: Seq<PeerEntry>) -> bool {
    forall|i: int, j: int|
        0 <= i < j < e.len() ==> (#[trigger] e[i]).1@ != (#[trigger] e[j]).1@ && !(e[i].2 matches Some(
            x,
        ) && tok_is(e[j].2, x@))
}

/// Every CID at most 20 bytes, every sequence number at least `lrpt`.
pub open spec fn peer_shape(e: Seq<PeerEntry>, lrpt: u64) -> bool {
    forall|i: int| 0 <= i < e.len() ==> (#[trigger] e[i]).1@.len() <= MAX_CID_LEN && e[i].0 >= lrpt
}

/// `PeerCids::rings_ok`'s body, opaque and over the two rings alone, so a fn that moves no ring keeps it by congruence.
#[verifier::opaque]
spec fn rings_of(active: SmallQ<PeerEntry>, rp: SmallQ<u64>) -> bool {
    &&& active.wf() && active.cap_spec() == PEER_CID_CAP
    &&& rp.wf() && rp.cap_spec() == 2 * PEER_CID_CAP + 1
}

/// The numbers owed: `again`, then each from `next` up to `end`.
#[verifier::opaque]
spec fn owed_of(again: Seq<u64>, next: u64, end: u64) -> Seq<u64> {
    again + seq_range(next, end)
}

/// `b` is `a` with `s` put in: owed again, before those that never went.
pub open spec fn owed_again(a: Seq<u64>, b: Seq<u64>, s: u64) -> bool {
    exists|k: int| 0 <= k <= a.len() && b == #[trigger] a.insert(k, s)
}

pub proof fn lemma_owed_again(a: Seq<u64>, b: Seq<u64>, s: u64)
    requires
        owed_again(a, b, s),
    ensures
        b.contains(s),
        forall|x: u64| #[trigger] a.contains(x) ==> b.contains(x),
{
    let k = choose|k: int| 0 <= k <= a.len() && b == #[trigger] a.insert(k, s);
    assert(b[k] == s);
    assert forall|x: u64| #[trigger] a.contains(x) implies b.contains(x) by {
        let i = choose|i: int| 0 <= i < a.len() && a[i] == x;
        assert(b[if i < k { i } else { i + 1 }] == x);
    }
}

/// Some entry of `e` has a sequence number above `s`.
pub open spec fn seq_above(e: Seq<PeerEntry>, s: u64) -> bool {
    exists|i: int| 0 <= i < e.len() && (#[trigger] e[i]).0 > s
}

/// The evicted paths' CIDs: none is active, and a later one is, so a late Retire Prior To in a repeat of one's
/// NEW_CONNECTION_ID (at most its own sequence number) still leaves a CID to send with.
#[verifier::opaque]
spec fn ev_ok(e: Seq<PeerEntry>, ev: EvictedCids, rpt: u64) -> bool {
    &&& ev.wf()
    &&& forall|i: int| 0 <= i < e.len() ==> (#[trigger] e[i]).0 <= VARINT_MAX
    &&& forall|s: u64| #[trigger] ev.gone_spec(s) && s >= rpt ==> !peer_has_seq(e, s) && seq_above(e, s)
    &&& ev_past(ev, rpt)
}

/// Each sequence number whose RETIRE_CONNECTION_ID is owed or unacknowledged for an evicted path was retired with it, or by
/// the client's Retire Prior To since: no active ID has it.
spec fn ev_past(ev: EvictedCids, rpt: u64) -> bool {
    &&& forall|i: int| 0 <= i < ev.pending_spec().len() ==> (#[trigger] ev.pending_spec()[i]) < rpt || ev.gone_spec(ev.pending_spec()[i])
    &&& forall|i: int| 0 <= i < ev.unacked_spec().len() ==> (#[trigger] ev.unacked_spec()[i]) < rpt || ev.gone_spec(ev.unacked_spec()[i])
}

/// Each connection ID whose RETIRE_CONNECTION_ID is owed or unacknowledged for an evicted path is one the peer gave.
spec fn ev_known(ev: EvictedCids, got: Map<u64, (Seq<u8>, Option<[u8; 16]>)>) -> bool {
    &&& forall|i: int| 0 <= i < ev.pending_spec().len() ==> got.dom().contains(#[trigger] ev.pending_spec()[i])
    &&& forall|i: int| 0 <= i < ev.unacked_spec().len() ==> got.dom().contains(#[trigger] ev.unacked_spec()[i])
    // ... and each retired with such a path is one too.
    &&& forall|s: u64| #[trigger] ev.gone_spec(s) ==> got.dom().contains(s)
}

/// `n` has `o`'s evicted CIDs, but for those below Retire Prior To.
pub open spec fn ev_kept(o: PeerCids, n: PeerCids) -> bool {
    &&& n.evict_pending_spec() == o.evict_pending_spec()
    &&& n.evict_unacked_spec() == o.evict_unacked_spec()
    &&& o.evict_room() ==> n.evict_room()
    &&& forall|s: u64| s >= n.largest_rpt_spec() ==> #[trigger] n.evicted(s) == o.evicted(s)
}

/// The connection IDs the peer issued to us (§5.1.2, §19.15).
pub struct PeerCids {
    /// The peer's handshake Source Connection ID was empty: we send zero-length DCIDs.
    zero_len: bool,
    /// Active CIDs, ascending sequence number.
    active: SmallQ<PeerEntry>,
    /// The sequence number of the CID we send with on the handshake path.
    current: u64,
    largest_rpt: u64,
    /// The RETIRE_CONNECTION_IDs owed: those whose packet was lost, then each number from `retire_next` up to `largest_rpt`.
    retire_again: SmallQ<u64>,
    retire_next: u64,
    /// Those sent and not yet acknowledged, at most `RETIRE_SLOTS`: past that the rest wait (`retire_ready`).
    retire_unacked: CapVec<u64>,
    /// The CIDs retired with an evicted path, and their RETIRE_CONNECTION_IDs (`evict_cid`).
    ev: EvictedCids,
    /// The peer's CIDs we have recorded (seq 0, and every NEW_CONNECTION_ID at or above the
    /// largest Retire Prior To), by sequence number. Not a complete receive log: a late seq
    /// below the largest Retire Prior To is already retired and is not recorded.
    received: Ghost<Map<u64, (Seq<u8>, Option<[u8; 16]>)>>,
    /// Sequence numbers whose RETIRE_CONNECTION_ID was acknowledged.
    acked: Ghost<Set<u64>>,
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-5.1.1
//# After processing a NEW_CONNECTION_ID frame and
//# adding and retiring active connection IDs, if the number of active
//# connection IDs exceeds the value advertised in its
//# active_connection_id_limit transport parameter, an endpoint MUST
//# close the connection with an error of type CONNECTION_ID_LIMIT_ERROR.
/// Rule 5: the error of NEW_CONNECTION_ID{seq, rpt, cid, token} against our limit. PROTOCOL_VIOLATION when the peer uses
/// a zero-length CID or reuses a sequence number, CID or token (RFC 9000 §19.15, §10.3.2); otherwise
/// CONNECTION_ID_LIMIT_ERROR when the active CIDs pass our limit (§5.1.1).
pub open spec fn allowed_new_cid_err(s: PeerCids, seq: u64, rpt: u64, cid: Seq<u8>, token: Seq<u8>, limit: u64, e: u64) -> bool {
    let active = s.entries();  // rfc-quantity: s.entries(): the peer's active CIDs, each (sequence number, CID, token) received and not retired (RFC 9000 §5.1.1, §19.15)
    if s.zero_len_spec()  // rfc-quantity: s.zero_len_spec(): the peer's handshake Source Connection ID is zero-length, so it may send no NEW_CONNECTION_ID (RFC 9000 §19.15)
        || peer_clash(active, seq, cid, token) {
        e == PROTOCOL_VIOLATION
    } else {
        &&& e == CONNECTION_ID_LIMIT_ERROR
        &&& !peer_same(active, seq, cid, token)
        &&& s.cid_limit_hit(seq, rpt, limit)  // rfc-quantity: s.cid_limit_hit(seq, rpt, limit): after adding this CID and retiring those below Retire Prior To, more active CIDs than the active_connection_id_limit we advertised (RFC 9000 §5.1.1)
    }
}

/// `allowed_new_cid_err` is not vacuous: an exact repeat with no increased Retire Prior To is no error (§19.15).
pub proof fn lemma_allowed_new_cid_err_rejects(s: PeerCids, seq: u64, rpt: u64, cid: Seq<u8>, token: Seq<u8>, limit: u64, e: u64)
    requires
        !s.zero_len_spec(),
        !peer_clash(s.entries(), seq, cid, token),
        peer_same(s.entries(), seq, cid, token),
        rpt <= s.largest_rpt_spec(),
    ensures
        !allowed_new_cid_err(s, seq, rpt, cid, token, limit, e),
{
}

impl PeerCids {
    /// What dropping it visits and frees, a term per buffer (no `..`: a new field fails to compile until it has one).
    pub closed spec fn drop_work(&self) -> nat {
        let PeerCids {
            zero_len: _,
            active,
            current: _,
            largest_rpt: _,
            retire_again,
            retire_next: _,
            retire_unacked: _retire_unacked,
            received: _,
            acked: _,
            ev,
        } = *self;
        active.drop_work() + crate::mem::sum_of(active@, |e: PeerEntry| peer_entry_drop(e))
        + retire_again.drop_work() + ev.drop_work()
        // `retire_unacked`: `Copy` elements.
        + 1
    }

    pub proof fn lemma_drop_work(&self)
        requires
            self.wf(),
        ensures
            self.drop_work() <= 4 * PEER_CID_CAP + 8 + crate::cid_evict::EVICT_RETIRE_CAP,
    {
        reveal(rings_of);
        self.lemma_wf();
        self.active.lemma_drop_work();
        self.retire_again.lemma_drop_work();
        assert(self.ev.wf()) by { reveal(ev_ok); }
        self.ev.lemma_drop_work();
        crate::mem::lemma_sum_of_le(self.active@, |e: PeerEntry| peer_entry_drop(e), 1);
    }

    /// The two rings are well formed, at their fixed capacities.
    closed spec fn rings_ok(&self) -> bool {
        rings_of(self.active, self.retire_again)
    }

    /// Everything but "at least one entry, and `current` names a used one".
    closed spec fn wf_parts(&self) -> bool {
        let e = self.active@;
        &&& self.rings_ok()
        &&& self.retire_unacked.wf() && self.retire_unacked.cap() == RETIRE_SLOTS
        &&& e.len() <= PEER_CID_CAP
        &&& peer_sorted(e)
        &&& peer_distinct(e)
        &&& peer_shape(e, self.largest_rpt)
        &&& self.zero_len ==> forall|i: int| 0 <= i < e.len() ==> (#[trigger] e[i]).1@.len() == 0
        &&& self.largest_rpt <= VARINT_MAX
        &&& self.retire_again@.len() + self.retire_unacked@.len() <= RETIRE_SLOTS
        &&& self.retire_next <= self.largest_rpt
        &&& forall|i: int|
            0 <= i < self.retire_pending_spec().len() ==> #[trigger] self.retire_pending_spec()[i]
                < self.largest_rpt
        &&& forall|i: int|
            0 <= i < self.retire_unacked@.len() ==> #[trigger] self.retire_unacked@[i]
                < self.largest_rpt
        &&& forall|i: int|
            0 <= i < e.len() ==> self.received@.dom().contains((#[trigger] e[i]).0)
                && self.received@[e[i].0] == (e[i].1@, e[i].2)
        &&& forall|s: u64| #[trigger]
            self.received@.dom().contains(s) ==> peer_has_seq(e, s)
                || self.retire_pending_spec().contains(s) || self.retire_unacked@.contains(s)
                || self.acked@.contains(s) || self.ev.gone_spec(s)
        &&& ev_ok(e, self.ev, self.largest_rpt)
        &&& ev_known(self.ev, self.received@)
        &&& forall|s: u64| s < self.largest_rpt ==> #[trigger] self.retired(s)
        &&& forall|s: u64| #[trigger] self.acked@.contains(s) ==> s < self.largest_rpt
        &&& self.acked@.finite()
        &&& self.retire_pending_spec().len() + self.retire_unacked@.len() + self.acked@.len() <= self.largest_rpt
    }

    pub closed spec fn wf(&self) -> bool {
        &&& self.wf_parts()
        &&& 1 <= self.active@.len()
        &&& peer_used(self.active@, self.current)
    }

    /// The record has each active entry, and at or past Retire Prior To no number but theirs and those retired with a
    /// path.
    pub proof fn lemma_recorded_held(&self)
        requires
            self.wf(),
        ensures
            forall|i: int| 0 <= i < self.entries().len() ==> self.received_cids().dom().contains((#[trigger] self.entries()[i]).0)
                && self.received_cids()[self.entries()[i].0].0 == self.entries()[i].1@,
            forall|s: u64| #[trigger] self.received_cids().dom().contains(s) && s >= self.largest_rpt_spec() ==> peer_has_seq(self.entries(), s)
                || self.evicted(s),
    {
        reveal(rings_of);
        assert forall|s: u64| #[trigger] self.received_cids().dom().contains(s) && s >= self.largest_rpt_spec() implies peer_has_seq(
            self.entries(), s) || self.evicted(s) by {
            assert(!self.retire_pending_spec().contains(s));
            assert(!self.retire_unacked@.contains(s));
            assert(!self.acked@.contains(s));
        }
    }

    /// Active entries, ascending sequence number.
    pub closed spec fn entries(&self) -> Seq<PeerEntry> {
        self.active@
    }

    pub closed spec fn zero_len_spec(&self) -> bool {
        self.zero_len
    }

    pub closed spec fn current_spec(&self) -> u64 {
        self.current
    }

    pub closed spec fn largest_rpt_spec(&self) -> u64 {
        self.largest_rpt
    }

    /// Every RETIRE_CONNECTION_ID owed for the peer's Retire Prior To, in the order they go.
    pub closed spec fn retire_pending_spec(&self) -> Seq<u64> {
        owed_of(self.retire_again@, self.retire_next, self.largest_rpt)
    }

    pub closed spec fn retire_unacked_spec(&self) -> Seq<u64> {
        self.retire_unacked@
    }

    /// Every CID the peer gave us, by sequence number (never forgotten, §5.1.2).
    pub closed spec fn received_cids(&self) -> Map<u64, (Seq<u8>, Option<[u8; 16]>)> {
        self.received@
    }

    pub closed spec fn acked(&self) -> Set<u64> {
        self.acked@
    }

    /// `s` was retired with an evicted path (`evict_cid`), and no Retire Prior To has passed it since.
    pub closed spec fn evicted(&self, s: u64) -> bool {
        self.ev.gone_spec(s)
    }

    /// RETIRE_CONNECTION_IDs owed for evicted paths, and sent but not yet acknowledged.
    pub closed spec fn evict_pending_spec(&self) -> Seq<u64> {
        self.ev.pending_spec()
    }

    pub closed spec fn evict_unacked_spec(&self) -> Seq<u64> {
        self.ev.unacked_spec()
    }

    /// The RETIRE_CONNECTION_IDs owed, for the peer's Retire Prior To and for evicted paths.
    pub open spec fn retires_owed(&self) -> nat {
        self.retire_pending_spec().len() + self.evict_pending_spec().len()
    }

    /// T7: the heap bytes held, a term per buffer (no `..`): each ring and list at its capacity, the CIDs' buffers.
    pub closed spec fn heap_bytes(&self) -> nat {
        let PeerCids {
            zero_len: _,
            active,
            current: _,
            largest_rpt: _,
            retire_again,
            retire_next: _,
            retire_unacked,
            received: _,
            acked: _,
            ev,
        } = *self;
        (PEER_ENTRY_BYTES as nat) * active.cap_spec() + crate::mem::sum_of(active@, |e: PeerEntry| e.1@.len())
            + (crate::mem::U64_SLOT_BYTES as nat) * retire_again.cap_spec() + 8 * retire_unacked.cap() + ev.heap_bytes()
    }

    pub proof fn lemma_heap(&self)
        requires
            self.wf(),
        ensures
            self.heap_bytes() <= peer_cids_mem(),
    {
        reveal(rings_of);
        self.lemma_wf();
        assert(self.ev.wf()) by { reveal(ev_ok); }
        self.ev.lemma_wf();
        let s = self.active@;
        assert forall|i: int| 0 <= i < s.len() implies (|e: PeerEntry| e.1@.len())(#[trigger] s[i])
            <= MAX_CID_LEN as nat by {
            assert(self.entries()[i] == s[i]);
        }
        crate::mem::lemma_sum_of_le(s, |e: PeerEntry| e.1@.len(), MAX_CID_LEN as nat);
        assert(s.len() * (MAX_CID_LEN as nat) <= (PEER_CID_CAP as nat) * (MAX_CID_LEN as nat)) by (nonlinear_arith)
            requires
                s.len() <= PEER_CID_CAP,
        ;
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-5.1.2
    //# An endpoint SHOULD limit the number of connection IDs it has retired
    //# locally for which RETIRE_CONNECTION_ID frames have not yet been
    //# acknowledged.
    /// One owed for the peer's Retire Prior To may go: fewer than `RETIRE_SLOTS` wait for their acknowledgment.
    pub open spec fn retire_ready(&self) -> bool {
        self.retire_pending_spec().len() > 0 && self.retire_unacked_spec().len() < RETIRE_SLOTS
    }

    /// None may go: none is owed for an evicted path, and of the others none, or `RETIRE_SLOTS` are out already.
    pub open spec fn retires_clear(&self) -> bool {
        !self.retire_ready() && self.evict_pending_spec().len() == 0
    }

    /// How many more may go before an acknowledgment.
    pub open spec fn retire_slack(&self) -> int {
        RETIRE_SLOTS - self.retire_unacked_spec().len() + self.evict_pending_spec().len()
    }

    pub open spec fn retire_queued(&self, s: u64) -> bool {
        self.retire_pending_spec().contains(s) || self.retire_unacked_spec().contains(s)
    }

    /// We have queued, sent or had acknowledged a RETIRE_CONNECTION_ID for `s`. Every
    /// sequence number below the largest Retire Prior To is retired (`wf`).
    pub open spec fn retired(&self, s: u64) -> bool {
        self.retire_queued(s) || self.acked().contains(s)
    }

    /// A RETIRE_CONNECTION_ID for `s` may go out: the peer told us to retire it, or gave it to us, and we no longer send under it.
    pub open spec fn may_retire(&self, s: u64) -> bool {
        &&& s < self.largest_rpt_spec() || self.received_cids().dom().contains(s)
        &&& !peer_has_seq(self.entries(), s)
    }

    pub open spec fn is_active_spec(&self, cid: &[u8]) -> bool {
        peer_has_cid(self.entries(), cid@)
    }

    /// NEW_CONNECTION_ID{seq, rpt} would exceed `local_limit` active CIDs after retiring (§5.1.1). A repeat adds none. How many
    /// wait to be retired is no error of ours to find (§5.1.2 MAY): what is owed past `RETIRE_SLOTS` waits (`retire_ready`).
    pub open spec fn cid_limit_hit(&self, seq: u64, rpt: u64, local_limit: u64) -> bool {
        seq >= self.largest_rpt_spec() && !self.evicted(seq) && self.entries().len() + 1 - count_below(self.entries(), rpt) > local_limit
    }

    /// The invariant, in terms of the accessors.
    pub proof fn lemma_wf(&self)
        requires
            self.wf(),
        ensures
            1 <= self.entries().len() <= PEER_CID_CAP,
            self.retire_unacked_spec().len() <= RETIRE_SLOTS,
            peer_sorted(self.entries()),
            peer_distinct(self.entries()),
            peer_shape(self.entries(), self.largest_rpt_spec()),
            peer_used(self.entries(), self.current_spec()),
            forall|s: u64| #[trigger]
                self.received_cids().dom().contains(s) ==> peer_has_seq(self.entries(), s)
                    || self.retire_queued(s) || self.acked().contains(s) || self.evicted(s),
            self.zero_len_spec() ==> forall|i: int| 0 <= i < self.entries().len() ==> (#[trigger] self.entries()[i]).1@.len() == 0,
            // `evict_cid`'s.
            forall|s: u64| #[trigger] self.evicted(s) && s >= self.largest_rpt_spec() ==> !peer_has_seq(self.entries(), s),
            forall|s: u64| #[trigger] self.evicted(s) ==> self.received_cids().dom().contains(s),
            self.evict_pending_spec().len() + self.evict_unacked_spec().len() <= crate::cid_evict::EVICT_RETIRE_CAP,
            forall|s: u64| s < self.largest_rpt_spec() ==> #[trigger] self.retired(s),
            entries_recv(self.entries(), self.received_cids()),
            forall|i: int| 0 <= i < self.entries().len() ==> self.received_cids().dom().contains((#[trigger] self.entries()[i]).0)
                && self.received_cids()[self.entries()[i].0] == (self.entries()[i].1@, self.entries()[i].2),
            forall|s: u64| #[trigger] self.received_cids().dom().contains(s) && s >= self.largest_rpt_spec() ==> peer_has_seq(self.entries(), s)
                || self.evicted(s),
            self.retire_pending_spec().len() + self.retire_unacked_spec().len() <= self.largest_rpt_spec(),
            forall|s: u64, c: Seq<u8>, t: Seq<u8>|
                #[trigger] peer_same(self.entries(), s, c, t) ==> !peer_clash(
                    self.entries(),
                    s,
                    c,
                    t,
                ),
    {
        reveal(entries_recv);
        reveal(ev_ok);
        self.ev.lemma_wf();
        assert forall|s: u64, c: Seq<u8>, t: Seq<u8>| #[trigger]
            peer_same(self.entries(), s, c, t) implies !peer_clash(self.entries(), s, c, t) by {
            lemma_same_not_clash(self.active@, s, c, t);
        }
    }

    /// A report of the RETIRE_CONNECTION_ID for `seq` (`retire_acked`, `retire_lost`) takes it out of those that wait, and
    /// puts none in.
    pub proof fn lemma_unacked_less(&self, n: PeerCids, seq: u64)
        requires
            self.wf(),
            self.retire_unacked_spec().contains(seq) ==> exists|i: int| 0 <= i < self.retire_unacked_spec().len() && #[trigger] self.retire_unacked_spec()[i]
                == seq && n.retire_unacked_spec() == self.retire_unacked_spec().remove(i),
            !self.retire_unacked_spec().contains(seq) ==> n.retire_unacked_spec() == self.retire_unacked_spec(),
        ensures
            forall|s: u64| #[trigger] n.retire_unacked_spec().contains(s) ==> self.retire_unacked_spec().contains(s) && s != seq,
    {
        self.lemma_unacked_apart();
        let u = self.retire_unacked_spec();
        if u.contains(seq) {
            let i = choose|i: int| 0 <= i < u.len() && #[trigger] u[i] == seq && n.retire_unacked_spec() == u.remove(i);
            assert forall|s: u64| #[trigger] n.retire_unacked_spec().contains(s) implies u.contains(s) && s != seq by {
                let j = choose|j: int| 0 <= j < n.retire_unacked_spec().len() && n.retire_unacked_spec()[j] == s;
                let k = if j < i { j } else { j + 1 };
                assert(u[k] == s && k != i);
            }
        }
    }

    /// Those sent and not yet acknowledged are as many IDs as they count, each told to be retired, and none of them is owed again: with
    /// `retired`, the three kinds are as many as the numbers below the largest Retire Prior To.
    pub proof fn lemma_unacked_apart(&self)
        requires
            self.wf(),
        ensures
            self.retire_unacked_spec().no_duplicates(),
            forall|s: u64| #[trigger] self.retire_unacked_spec().contains(s) ==> s < self.largest_rpt_spec() && !self.retire_pending_spec().contains(s),
    {
        let (p, u, a, n) = (self.retire_pending_spec(), self.retire_unacked@, self.acked@, self.largest_rpt);
        let (ps, us) = (p.to_set(), u.to_set());
        let all = Set::<u64>::range(0, n);
        vstd::set_lib::range_set_properties::<u64>(0, n);
        p.lemma_cardinality_of_set();
        u.lemma_cardinality_of_set();
        vstd::set_lib::lemma_len_union(ps, us);
        vstd::set_lib::lemma_len_union(ps.union(us), a);
        assert forall|s: u64| all.contains(s) implies ps.union(us).union(a).contains(s) by {
            assert(self.retired(s));
        }
        vstd::set_lib::lemma_len_subset(all, ps.union(us).union(a));
        assert(us.len() == u.len());
        u.lemma_no_dup_set_cardinality();
        assert forall|s: u64| #[trigger] u.contains(s) implies s < n && !p.contains(s) by {
            if p.contains(s) {
                assert(ps.union(us) =~= ps.union(us.remove(s)));
                vstd::set_lib::lemma_len_union(ps, us.remove(s));
            }
        }
    }

    pub fn new(scid0: &[u8]) -> (r: PeerCids)
        requires
            scid0@.len() <= MAX_CID_LEN,
        ensures
            r.wf(),
            r.zero_len_spec() == (scid0@.len() == 0),
            r.entries().len() == 1,
            r.entries()[0].0 == 0 && r.entries()[0].1@ == scid0@ && r.entries()[0].2 is None
                && r.entries()[0].3 && r.entries()[0].4 == 0,
            r.received_cids() == Map::<u64, (Seq<u8>, Option<[u8; 16]>)>::empty().insert(0u64, (scid0@, None)),
            r.current_spec() == 0,
            r.largest_rpt_spec() == 0,
            crate::api_spec::conn_held::unmarked(r),
            r.retire_pending_spec().len() + r.retire_unacked_spec().len() == 0,
            r.evict_pending_spec().len() + r.evict_unacked_spec().len() == 0,
            r.evict_room(),
            forall|s: u64| !#[trigger] r.evicted(s),
    {
        proof { reveal(rings_of); reveal(ev_ok); reveal(crate::api_spec::conn_held::unmarked); }
        let mut active: SmallQ<PeerEntry> = SmallQ::new(PEER_CID_CAP as usize);
        active.push((0u64, exact_copy(scid0), None, true, 0));
        let r = PeerCids {
            zero_len: scid0.len() == 0,
            active,
            current: 0,
            largest_rpt: 0,
            retire_again: SmallQ::new(2 * PEER_CID_CAP as usize + 1),
            retire_next: 0,
            retire_unacked: CapVec::new(RETIRE_SLOTS),
            ev: EvictedCids::new(),
            received: Ghost(Map::empty().insert(0u64, (scid0@, None))),
            acked: Ghost(Set::empty()),
        };
        assert(r.active@[0].0 == 0u64);
        assert(r.retire_pending_spec().len() == 0) by { reveal(owed_of); }
        r
    }

    /// Raises the largest Retire Prior To to `rpt`: queues a RETIRE_CONNECTION_ID for every
    /// seq in `[largest_rpt, rpt)`, received or not (each is below a seq the peer sent, so the
    /// peer issued it), and drops the first `k` entries (the active ones among them).
    fn retire_prefix(&mut self, k: usize, rpt: u64, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf_parts(),
            old(bud).n() >= c_pc_prefix(),
            rpt <= VARINT_MAX,
            k <= old(self).active@.len(),
            forall|j: int| 0 <= j < k ==> (#[trigger] old(self).active@[j]).0 < rpt,
            forall|j: int|
                k <= j < old(self).active@.len() ==> (#[trigger] old(self).active@[j]).0 >= rpt,
        ensures
            final(self).acked() == old(self).acked(),
            final(bud).asked() <= old(bud).asked(),
            old(bud).n() - final(bud).n() <= c_pc_prefix(),
            final(self).wf_parts(),
            final(self).active@ == old(self).active@.skip(k as int),
            final(self).retire_pending_spec() == old(self).retire_pending_spec() + seq_range(
                old(self).largest_rpt,
                rpt,
            ),
            final(self).largest_rpt == if rpt > old(self).largest_rpt {
                rpt
            } else {
                old(self).largest_rpt
            },
            final(self).retire_unacked == old(self).retire_unacked,
            final(self).current == old(self).current,
            final(self).zero_len == old(self).zero_len,
            final(self).received == old(self).received,
            final(self).acked == old(self).acked,
            ev_kept(*old(self), *final(self)),
    {
        proof { reveal(rings_of); }
        assert(self.ev.wf()) by { reveal(ev_ok); }
        let ghost e0 = self.active@;
        let ghost rp0 = self.retire_pending_spec();
        let ghost l0 = self.largest_rpt;
        self.active.drop_front(k, Tracked(bud));
        if rpt > self.largest_rpt {
            self.ev.prune(rpt, Tracked(bud));
            self.largest_rpt = rpt;
        }
        assert(self.retire_pending_spec() =~= rp0 + seq_range(l0, rpt)) by { reveal(owed_of); }
        proof {
            lemma_ev_skip(e0, old(self).ev, l0, k as int, self.ev, self.largest_rpt);
            let e = self.active@;
            let p = seq_range(l0, rpt);
            let rp = self.retire_pending_spec();
            assert(e =~= e0.skip(k as int));
            assert forall|j: int| 0 <= j < e.len() implies #[trigger] e[j] == e0[j + k] by {}
            assert forall|j: int| 0 <= j < rp.len() implies #[trigger] rp[j] < self.largest_rpt by {
                if j >= rp0.len() {
                    assert(rp[j] == p[j - rp0.len()]);
                }
            }
            // Every seq in [l0, rpt) is now pending.
            assert forall|x: u64| l0 <= x < rpt implies rp.contains(x) by {
                assert(rp[rp0.len() + (x - l0)] == x);
            }
            assert forall|x: u64| rp0.contains(x) implies rp.contains(x) by {
                let w = choose|w: int| 0 <= w < rp0.len() && rp0[w] == x;
                assert(rp[w] == x);
            }
            assert forall|x: u64| #[trigger] self.received@.dom().contains(x) implies peer_has_seq(e, x)
                || rp.contains(x) || self.retire_unacked@.contains(x) || self.acked@.contains(x)
                || self.ev.gone_spec(x) by {
                if x < l0 {
                    assert(old(self).retired(x));
                }
                if peer_has_seq(e0, x) {
                    let w = choose|w: int| 0 <= w < e0.len() && (#[trigger] e0[w]).0 == x;
                    if w < k {
                        assert(l0 <= x < rpt);
                    } else {
                        assert(e[w - k] == e0[w]);
                    }
                }
            }
            assert forall|x: u64| x < self.largest_rpt implies #[trigger] self.retired(x) by {
                if x < l0 {
                    assert(old(self).retired(x));
                }
            }
        }
    }

    /// Inserts the new entry (seq, cid, token, unused) in sequence order.
    fn insert_entry(&mut self, seq: u64, cid: &[u8], token: [u8; 16], Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf_parts(),
            old(bud).n() >= 2 * c_pc_walk(),
            old(self).active@.len() < PEER_CID_CAP,
            !peer_has_seq(old(self).active@, seq),
            !peer_clash(old(self).active@, seq, cid@, token@),
            seq >= old(self).largest_rpt,
            seq <= VARINT_MAX,
            !old(self).evicted(seq),
            !old(self).zero_len,
            1 <= cid@.len() <= MAX_CID_LEN,
        ensures
            final(self).acked() == old(self).acked(),
            final(bud).asked() <= old(bud).asked() + m_cid(),
            old(bud).n() - final(bud).n() <= 2 * c_pc_walk(),
            final(self).wf_parts(),
            final(self).active@.len() == old(self).active@.len() + 1,
            peer_same(final(self).active@, seq, cid@, token@),
            forall|s: u64| #[trigger]
                peer_has_seq(final(self).active@, s) <==> peer_has_seq(old(self).active@, s) || s
                    == seq,
            forall|c: Seq<u8>| #[trigger]
                peer_has_cid(final(self).active@, c) <==> peer_has_cid(old(self).active@, c) || c
                    == cid@,
            forall|s: u64| #[trigger]
                peer_used(final(self).active@, s) <==> peer_used(old(self).active@, s),
            went_kept(old(self).active@, final(self).active@),
            final(self).current == old(self).current,
            final(self).largest_rpt == old(self).largest_rpt,
            final(self).retire_again == old(self).retire_again,
            final(self).retire_next == old(self).retire_next,
            final(self).retire_unacked == old(self).retire_unacked,
            final(self).zero_len == old(self).zero_len,
            final(self).received@ == old(self).received@.insert(seq, (cid@, Some(token))),
            final(self).acked == old(self).acked,
            final(self).ev == old(self).ev,
    {
        proof { reveal(rings_of); }
        let ghost e0 = self.active@;
        let mut pos: usize = 0;
        while pos < self.active.len() && self.active.get(pos).0 < seq
            invariant
                bud.asked() <= old(bud).asked(),
                self.rings_ok(),
                self.active.wf(),
                e0 == self.active@,
                pos <= e0.len(),
                forall|j: int| 0 <= j < pos ==> (#[trigger] e0[j]).0 < seq,
                e0.len() < PEER_CID_CAP,
                old(bud).n() >= 2 * c_pc_walk(),
                old(bud).n() - bud.n() == pos,
            decreases e0.len() - pos,
        {
            tick(Tracked(bud), 1);
            proof { reveal(rings_of); }
            pos = pos + 1;
        }
        let x: PeerEntry = (seq, crate::mem::exact_copy_in(cid, Tracked(Budget::room(bud, m_cid()))), Some(token), false, 0);
        let ghost xv = x;
        self.active.insert(pos, x, Tracked(bud));
        self.received = Ghost(self.received@.insert(seq, (cid@, Some(token))));
        proof {
            if pos < e0.len() {
                assert(e0[pos as int].0 != seq);
            }
            lemma_insert_sorted(e0, pos as int, xv);
            lemma_insert_distinct(e0, pos as int, xv, cid@, token@);
            lemma_insert_members(e0, pos as int, xv);
            lemma_went_insert(e0, pos as int, xv);
            lemma_insert_index(e0, pos as int, xv);
            lemma_ev_insert(e0, pos as int, xv, self.ev, self.largest_rpt);
            assert forall|x: u64| x < self.largest_rpt implies #[trigger] self.retired(x) by {
                assert(old(self).retired(x));
            }
            let e = self.active@;
            assert(e[pos as int] == xv);
            assert(same_at(e[pos as int], seq, cid@, token@));
            assert forall|i: int| 0 <= i < e.len() implies self.received@.dom().contains(
                (#[trigger] e[i]).0,
            ) && self.received@[e[i].0] == (e[i].1@, e[i].2) by {
                if i != pos {
                    let io = if i < pos { i } else { i - 1 };
                    assert(e[i] == e0[io]);
                    assert(e0[io].0 != seq);
                }
            }
            assert forall|s: u64| #[trigger] self.received@.dom().contains(s) implies peer_has_seq(e, s)
                || self.retire_pending_spec().contains(s) || self.retire_unacked@.contains(s)
                || self.acked@.contains(s) || self.ev.gone_spec(s) by {
                if s == seq {
                    assert(e[pos as int].0 == seq);
                } else {
                    assert(old(self).received@.dom().contains(s));
                }
            }
        }
    }

    /// If `current` was retired, the lowest active CID becomes current and is marked used.
    fn fix_current(&mut self, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf_parts(),
            1 <= old(self).active@.len(),
            old(bud).n() >= c_pc_walk() + 1,
        ensures
            final(self).acked() == old(self).acked(),
            final(bud).asked() <= old(bud).asked(),
            old(bud).n() - final(bud).n() <= c_pc_walk() + 1,
            final(self).wf(),
            final(self).active@.len() == old(self).active@.len(),
            forall|i: int|
                0 <= i < final(self).active@.len() ==> (#[trigger] final(self).active@[i]).0 == old(self).active@[i].0 && final(self).active@[i].1 == old(self).active@[i].1 && final(self).active@[i].2 == old(self).active@[i].2,
            forall|s: u64| #[trigger]
                peer_has_seq(final(self).active@, s) <==> peer_has_seq(old(self).active@, s),
            forall|c: Seq<u8>| #[trigger]
                peer_has_cid(final(self).active@, c) <==> peer_has_cid(old(self).active@, c),
            forall|s: u64| #[trigger]
                peer_used(final(self).active@, s) <==> peer_used(old(self).active@, s) || s
                    == final(self).current,
            went_kept(old(self).active@, final(self).active@),
            peer_has_seq(old(self).active@, old(self).current) ==> final(self).current == old(self).current,
            !peer_has_seq(old(self).active@, old(self).current) ==> forall|s: u64|
                peer_has_seq(final(self).active@, s) ==> final(self).current <= s,
            final(self).largest_rpt == old(self).largest_rpt,
            final(self).retire_again == old(self).retire_again,
            final(self).retire_next == old(self).retire_next,
            final(self).retire_unacked == old(self).retire_unacked,
            final(self).zero_len == old(self).zero_len,
            final(self).received == old(self).received,
            final(self).acked == old(self).acked,
            final(self).ev == old(self).ev,
    {
        proof { reveal(rings_of); }
        let ghost e0 = self.active@;
        let mut i: usize = 0;
        while i < self.active.len()
            invariant
                bud.asked() <= old(bud).asked(),
                self.rings_ok(),
                e0 == self.active@,
                *self == *old(self),
                old(self).wf_parts(),
                i <= e0.len(),
                forall|j: int| 0 <= j < i ==> (#[trigger] e0[j]).0 != self.current,
                old(bud).n() >= c_pc_walk() + 1,
                old(bud).n() - bud.n() == i,
            decreases e0.len() - i,
        {
            tick(Tracked(bud), 1);
            proof { reveal(rings_of); }
            if self.active.get(i).0 == self.current {
                if !self.active.get(i).3 {
                    // `wf_parts` alone does not say `current` is used; mark it.
                    let e = self.active.replace(i, (0u64, Vec::new(), None, false, 0));
                    self.active.set(i, (e.0, e.1, e.2, true, e.4));
                    proof {
                        let e1 = self.active@;
                        assert(e1 =~= e0.update(i as int, (e.0, e.1, e.2, true, e.4)));
                        assert(self.rings_ok());
                        lemma_mark_parts(*old(self), *self, i as int);
                        lemma_update_used(e0, i as int, self.largest_rpt);
                        lemma_used_after_mark(e0, i as int);
                        lemma_went_update(e0, i as int, (e.0, e.1, e.2, true, e.4));
                        assert(e1[i as int].0 == self.current && e1[i as int].3);
                        assert(peer_has_seq(e0, self.current));
                    }
                    return;
                }
                proof {
                    assert(e0[i as int].0 == self.current && e0[i as int].3);
                    lemma_went_same(e0);
                    assert(peer_used(e0, self.current));
                    assert(peer_has_seq(e0, self.current));
                    assert forall|s: u64| #[trigger] peer_used(e0, s) <==> peer_used(e0, s) || s
                        == self.current by {}
                }
                return;
            }
            i = i + 1;
        }
        tick(Tracked(bud), 1);
        let e = self.active.replace(0, (0u64, Vec::new(), None, false, 0));
        let s = e.0;
        self.active.set(0, (e.0, e.1, e.2, true, e.4));
        self.current = s;
        proof {
            let e1 = self.active@;
            assert(e1 =~= e0.update(0, (e.0, e.1, e.2, true, e.4)));
            lemma_mark_parts(*old(self), *self, 0);
            lemma_update_used(e0, 0, self.largest_rpt);
            lemma_used_after_mark(e0, 0);
            lemma_went_update(e0, 0, (e.0, e.1, e.2, true, e.4));
            assert(e1[0].0 == s && e1[0].3);
            assert forall|t: u64| peer_has_seq(e1, t) implies s <= t by {
                let w = choose|w: int| 0 <= w < e1.len() && (#[trigger] e1[w]).0 == t;
                if w > 0 {
                    assert(e0[0].0 < e0[w].0);
                }
            }
        }
    }

    /// `on_new_cid` past the scan: a frame whose sequence number, CID and token no active entry holds (split for the
    /// rlimit). Late (rule 4), a repeat of an evicted path's CID, or fresh (rule 5).
    fn on_unseen_cid(
        &mut self,
        k: usize,
        seq: u64,
        rpt: u64,
        cid: &[u8],
        token: [u8; 16],
        local_limit: u64,
        Tracked(bud): Tracked<&mut Budget>,
    ) -> (r: Result<(), u64>)
        requires
            old(self).wf(),
            !old(self).zero_len_spec(),
            old(bud).n() >= c_new_unseen(),
            rpt <= seq,
            seq <= VARINT_MAX,
            1 <= cid@.len() <= MAX_CID_LEN,
            2 <= local_limit <= PEER_CID_CAP,
            !peer_same(old(self).active@, seq, cid@, token@),
            !peer_clash(old(self).active@, seq, cid@, token@),
            k == count_below(old(self).active@, rpt),
            k <= old(self).active@.len(),
            forall|j: int| 0 <= j < k ==> (#[trigger] old(self).active@[j]).0 < rpt,
            forall|j: int| k <= j < old(self).active@.len() ==> (#[trigger] old(self).active@[j]).0 >= rpt,
        ensures
            final(self).acked() == old(self).acked(),
            final(bud).asked() <= old(bud).asked() + m_cid(),
            old(bud).n() - final(bud).n() <= c_new_unseen(),
            final(self).wf(),
            r is Err ==> *final(self) == *old(self),
            r is Err ==> r == Err::<(), u64>(CONNECTION_ID_LIMIT_ERROR),
            r matches Err(e) ==> allowed_new_cid_err(*old(self), seq, rpt, cid@, token@, local_limit, e),
            r is Err <==> old(self).cid_limit_hit(seq, rpt, local_limit),
            r is Ok ==> entries_survive(old(self).entries(), final(self).entries()),
            r is Ok ==> marks_moved(*old(self), *final(self)),
            final(self).zero_len_spec() == old(self).zero_len_spec(),
            r is Ok ==> final(self).received_cids() == if peer_has_seq(old(self).entries(), seq) || seq < old(self).largest_rpt_spec() || old(self).evicted(seq) {
                old(self).received_cids()
            } else {
                old(self).received_cids().insert(seq, (cid@, Some(token)))
            },
            // §9.5.
            r is Ok ==> cids_step(old(self).entries(), old(self).received_cids(), final(self).entries(), final(self).received_cids()),
            r is Ok && !old(self).evicted(seq) && seq >= old(
                self).largest_rpt_spec() ==> final(self).entries().len() <= local_limit,
            r is Ok && seq < old(
                self).largest_rpt_spec() ==> *final(self) == *old(self) && old(self).retired(seq),
            // A late repeat of a CID retired with its path brings nothing back; its Retire Prior To counts.
            r is Ok && old(self).evicted(seq) && seq >= old(self).largest_rpt_spec() ==> {
                &&& rpt <= old(self).largest_rpt_spec() ==> *final(self) == *old(self)
                &&& rpt > old(self).largest_rpt_spec() ==> cids_raised(*old(self), *final(self), rpt)
            },
            r is Ok ==> ev_kept(*old(self), *final(self)),
            r is Ok && !old(self).evicted(seq) && seq >= old(self).largest_rpt_spec() ==> {
                &&& final(self).largest_rpt_spec() == if rpt > old(self).largest_rpt_spec() {
                    rpt
                } else {
                    old(self).largest_rpt_spec()
                }
                &&& forall|s: u64| #[trigger]
                    peer_has_seq(final(self).entries(), s) <==> (s == seq || (peer_has_seq(
                        old(self).entries(),
                        s,
                    ) && s >= rpt))
                &&& forall|c: Seq<u8>| #[trigger]
                    peer_has_cid(final(self).entries(), c) ==> c == cid@ || peer_has_cid(
                        old(self).entries(),
                        c,
                    )
                &&& final(self).largest_rpt_spec() == old(self).largest_rpt_spec() ==> forall|
                    c: Seq<u8>,
                | #[trigger]
                    peer_has_cid(old(self).entries(), c) ==> peer_has_cid(final(self).entries(), c)
                &&& rpt_applied(*old(self), *final(self), seq, cid@, token@, rpt)
                // An ID is left unused, unless the new one is the one now sent with.
                &&& final(self).current_spec() != seq ==> exists|i: int| 0 <= i < final(self).entries().len() && !(#[trigger] final(self).entries()[i]).3
            },
    {
        proof { reveal(rings_of); }
        proof {
            lemma_entries_survive_same(self.active@);
            lemma_cids_step_same(self.active@, self.received@);
        }
        proof {
            if peer_has_seq(self.active@, seq) {
                let w = choose|w: int| 0 <= w < self.active@.len() && (#[trigger] self.active@[w]).0 == seq;
                assert(same_at(self.active@[w], seq, cid@, token@) || clash_at(self.active@[w], seq, cid@, token@));
            }
        }
        if seq < self.largest_rpt {
            assert(self.retired(seq));
            proof { lemma_marks_moved(*old(self), *self); }
            return Ok(());
        }
        proof { reveal(ev_ok); }
        if self.ev.is_gone(seq, Tracked(bud)) {
            assert(self.evicted(seq));
            if rpt <= self.largest_rpt {
                proof { lemma_marks_moved(*old(self), *self); }
                return Ok(());
            }
            self.gone_raise(k, rpt, Ghost(seq), Tracked(bud));
            proof { lemma_marks_moved(*old(self), *self); }
            return Ok(());
        }
        if self.active.len() as u64 + 1 - k as u64 > local_limit {
            return Err(CONNECTION_ID_LIMIT_ERROR);
        }
        self.add_fresh(k, seq, rpt, cid, token, Ghost(local_limit), Tracked(bud));
        proof { lemma_marks_moved(*old(self), *self); }
        Ok(())
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-19.15
    //# An endpoint that is sending packets with a zero-length Destination
    //# Connection ID MUST treat receipt of a NEW_CONNECTION_ID frame as a
    //# connection error of type PROTOCOL_VIOLATION.
    //
    //= https://www.rfc-editor.org/rfc/rfc9000#section-19.15
    //# Receipt
    //# of the same frame multiple times MUST NOT be treated as a connection
    //# error.
    //
    //= https://www.rfc-editor.org/rfc/rfc9000#section-19.15
    //# A receiver
    //# MUST ignore any Retire Prior To fields that do not increase the
    //# largest received Retire Prior To value.
    //
    //= https://www.rfc-editor.org/rfc/rfc9000#section-19.15
    //# An endpoint that receives a NEW_CONNECTION_ID frame with a sequence
    //# number smaller than the Retire Prior To field of a previously
    //# received NEW_CONNECTION_ID frame MUST send a corresponding
    //# RETIRE_CONNECTION_ID frame that retires the newly received connection
    //# ID, unless it has already done so for that sequence number.
    //
    //= https://www.rfc-editor.org/rfc/rfc9000#section-5.1.1
    //# After processing a NEW_CONNECTION_ID frame and
    //# adding and retiring active connection IDs, if the number of active
    //# connection IDs exceeds the value advertised in its
    //# active_connection_id_limit transport parameter, an endpoint MUST
    //# close the connection with an error of type CONNECTION_ID_LIMIT_ERROR.
    //
    //= https://www.rfc-editor.org/rfc/rfc9000#section-5.1.2
    //# Upon receipt of an increased Retire Prior To field, the peer MUST
    //# stop using the corresponding connection IDs and retire them with
    //# RETIRE_CONNECTION_ID frames before adding the newly provided
    //# connection ID to the set of active connection IDs.
    //
    //= https://www.rfc-editor.org/rfc/rfc9000#section-5.1.2
    //# An endpoint MUST
    //# NOT forget a connection ID without retiring it, though it MAY choose
    //# to treat having connection IDs in need of retirement that exceed this
    //# limit as a connection error of type CONNECTION_ID_LIMIT_ERROR.
    /// Processes NEW_CONNECTION_ID{seq, rpt, cid, token} against our advertised
    /// `active_connection_id_limit` (`local_limit`). In order:
    /// 1. zero-length peer CIDs: PROTOCOL_VIOLATION (§19.15);
    /// 2. an exact repeat: Ok, nothing changes (§19.15), unless its `rpt` increases the
    ///    largest Retire Prior To: then the older CIDs are retired as in 5 (§5.1.2), and the
    ///    repeated CID stays;
    /// 3. the same seq with another CID or token, or the CID or token under another seq:
    ///    PROTOCOL_VIOLATION (§19.15 and §10.3.2 MAYs);
    /// 4. seq below the largest Retire Prior To (late, or a replay): Ok, nothing changes. Its
    ///    RETIRE_CONNECTION_ID was already queued when Retire Prior To passed it (§19.15
    ///    "unless it has already done so"), so a replay is never an error (§19.15);
    ///    A repeat of a CID retired with an evicted path (`evict_cid`) likewise adds nothing, but an increased
    ///    `rpt` in it retires as in 5;
    /// 5. otherwise retire every seq below an increased `rpt` (a smaller one is ignored),
    ///    received or not, add the CID, and if `current` was retired switch to the lowest
    ///    active one.
    /// The limit (§5.1.1, the active count after retiring) is judged before anything changes, and an
    /// Err leaves the state unchanged (preflight I4), so `wf` holds on every path. Callers
    /// re-check every stored peer CID whenever `largest_rpt` increased; `current` can stay
    /// put while another used CID is retired.
    #[verifier::spinoff_prover]
    pub fn on_new_cid(
        &mut self,
        seq: u64,
        rpt: u64,
        cid: &[u8],
        token: [u8; 16],
        local_limit: u64,
        Tracked(bud): Tracked<&mut Budget>,
    ) -> (r: Result<(), u64>)
        requires
            old(self).wf(),
            old(bud).n() >= c_pc_new(),
            rpt <= seq,
            seq <= VARINT_MAX,
            1 <= cid@.len() <= MAX_CID_LEN,
            2 <= local_limit <= PEER_CID_CAP,
        ensures
            final(self).acked() == old(self).acked(),
            final(bud).asked() <= old(bud).asked() + m_cid(),
            old(bud).n() - final(bud).n() <= c_pc_new(),
            final(self).wf(),
            r is Err ==> *final(self) == *old(self),
            r is Err ==> r == Err::<(), u64>(PROTOCOL_VIOLATION) || r == Err::<(), u64>(
                CONNECTION_ID_LIMIT_ERROR,
            ),
            // Rule 5, both ways.
            r matches Err(e) ==> allowed_new_cid_err(*old(self), seq, rpt, cid@, token@, local_limit, e),
            forall|e: u64| #[trigger] allowed_new_cid_err(*old(self), seq, rpt, cid@, token@, local_limit, e)
                ==> r == Err::<(), u64>(e),
            r is Ok ==> entries_survive(old(self).entries(), final(self).entries()),
            r is Ok ==> marks_moved(*old(self), *final(self)),
            final(self).zero_len_spec() == old(self).zero_len_spec(),
            r is Ok ==> final(self).received_cids() == if peer_has_seq(old(self).entries(), seq) || seq < old(self).largest_rpt_spec() || old(self).evicted(seq) {
                old(self).received_cids()
            } else {
                old(self).received_cids().insert(seq, (cid@, Some(token)))
            },
            // §9.5.
            r is Ok ==> cids_step(old(self).entries(), old(self).received_cids(), final(self).entries(), final(self).received_cids()),
            (r == Err::<(), u64>(PROTOCOL_VIOLATION)) <==> (old(self).zero_len_spec()
                || peer_clash(old(self).entries(), seq, cid@, token@)),
            (r == Err::<(), u64>(CONNECTION_ID_LIMIT_ERROR)) <==> (!old(self).zero_len_spec()
                && !peer_clash(old(self).entries(), seq, cid@, token@) && !peer_same(
                old(self).entries(),
                seq,
                cid@,
                token@,
            ) && old(self).cid_limit_hit(seq, rpt, local_limit)),
            !old(self).zero_len_spec() && peer_same(old(self).entries(), seq, cid@, token@) && rpt
                <= old(self).largest_rpt_spec() ==> *final(self) == *old(self),
            r is Ok && peer_same(old(self).entries(), seq, cid@, token@) && rpt > old(
                self).largest_rpt_spec() ==> {
                &&& final(self).largest_rpt_spec() == rpt
                &&& forall|s: u64| #[trigger]
                    peer_has_seq(final(self).entries(), s) <==> (peer_has_seq(old(self).entries(), s)
                        && s >= rpt)
                &&& forall|c: Seq<u8>| #[trigger]
                    peer_has_cid(final(self).entries(), c) ==> peer_has_cid(old(self).entries(), c)
                &&& final(self).entries().len() <= old(self).entries().len()
                &&& rpt_applied(*old(self), *final(self), seq, cid@, token@, rpt)
            },
            r is Ok && !peer_same(old(self).entries(), seq, cid@, token@) && !old(self).evicted(seq) && seq >= old(
                self).largest_rpt_spec() ==> final(self).entries().len() <= local_limit,
            r is Ok && !peer_same(old(self).entries(), seq, cid@, token@) && seq < old(
                self).largest_rpt_spec() ==> *final(self) == *old(self) && old(self).retired(seq),
            // A late repeat of a CID retired with its path brings nothing back; its Retire Prior To counts.
            r is Ok && old(self).evicted(seq) && seq >= old(self).largest_rpt_spec() ==> {
                &&& rpt <= old(self).largest_rpt_spec() ==> *final(self) == *old(self)
                &&& rpt > old(self).largest_rpt_spec() ==> cids_raised(*old(self), *final(self), rpt)
            },
            r is Ok ==> ev_kept(*old(self), *final(self)),
            r is Ok && !peer_same(old(self).entries(), seq, cid@, token@) && !old(self).evicted(seq) && seq >= old(self).largest_rpt_spec() ==> {
                &&& final(self).largest_rpt_spec() == if rpt > old(self).largest_rpt_spec() {
                    rpt
                } else {
                    old(self).largest_rpt_spec()
                }
                &&& forall|s: u64| #[trigger]
                    peer_has_seq(final(self).entries(), s) <==> (s == seq || (peer_has_seq(
                        old(self).entries(),
                        s,
                    ) && s >= rpt))
                &&& forall|c: Seq<u8>| #[trigger]
                    peer_has_cid(final(self).entries(), c) ==> c == cid@ || peer_has_cid(
                        old(self).entries(),
                        c,
                    )
                &&& final(self).largest_rpt_spec() == old(self).largest_rpt_spec() ==> forall|
                    c: Seq<u8>,
                | #[trigger]
                    peer_has_cid(old(self).entries(), c) ==> peer_has_cid(final(self).entries(), c)
                &&& rpt_applied(*old(self), *final(self), seq, cid@, token@, rpt)
                // An ID is left unused, unless the new one is the one now sent with.
                &&& final(self).current_spec() != seq ==> exists|i: int| 0 <= i < final(self).entries().len() && !(#[trigger] final(self).entries()[i]).3
            },
    {
        proof { reveal(rings_of); }
        if self.zero_len {
            return Err(PROTOCOL_VIOLATION);
        }
        let (same, clash) = match_scan(&self.active, seq, cid, &token, Tracked(bud));
        let k = count_prefix(&self.active, rpt, Tracked(bud));
        proof {
            lemma_same_not_clash(self.active@, seq, cid@, token@);
        }
        proof {
            lemma_entries_survive_same(self.active@);
            lemma_cids_step_same(self.active@, self.received@);
        }
        if same {
            if rpt <= self.largest_rpt {
                proof { lemma_marks_moved(*old(self), *self); }
                return Ok(());
            }
            self.repeat_raise(k, rpt, Ghost(seq), Ghost(cid@), Ghost(token@), Tracked(bud));
            proof {
                lemma_entries_survive(*old(self), *self, seq, cid@, token@);
                lemma_marks_moved(*old(self), *self);
            }
            return Ok(());
        }
        if clash {
            return Err(PROTOCOL_VIOLATION);
        }
        self.on_unseen_cid(k, seq, rpt, cid, token, local_limit, Tracked(bud))
    }

    /// Step 5 of `on_new_cid`, once the limit passed: retire every seq below an increased
    /// `rpt`, add the CID, and fix `current` (split from `on_new_cid` for the rlimit; it cannot
    /// fail).
    #[verifier::spinoff_prover]
    fn add_fresh(&mut self, k: usize, seq: u64, rpt: u64, cid: &[u8], token: [u8; 16], Ghost(local_limit): Ghost<u64>, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            !old(self).zero_len,
            old(bud).n() >= c_pc_prefix() + 3 * c_pc_walk() + 1,
            rpt <= seq,
            seq <= VARINT_MAX,
            1 <= cid@.len() <= MAX_CID_LEN,
            2 <= local_limit <= PEER_CID_CAP,
            !peer_same(old(self).active@, seq, cid@, token@),
            !peer_clash(old(self).active@, seq, cid@, token@),
            seq >= old(self).largest_rpt,
            !old(self).evicted(seq),
            k == count_below(old(self).active@, rpt),
            k <= old(self).active@.len(),
            forall|j: int| 0 <= j < k ==> (#[trigger] old(self).active@[j]).0 < rpt,
            forall|j: int|
                k <= j < old(self).active@.len() ==> (#[trigger] old(self).active@[j]).0 >= rpt,
            old(self).active@.len() + 1 - k <= local_limit,
        ensures
            final(self).acked() == old(self).acked(),
            final(bud).asked() <= old(bud).asked() + m_cid(),
            old(bud).n() - final(bud).n() <= c_pc_prefix() + 3 * c_pc_walk() + 1,
            final(self).wf(),
            entries_survive(old(self).entries(), final(self).entries()),
            final(self).zero_len_spec() == old(self).zero_len_spec(),
            final(self).received_cids() == old(self).received_cids().insert(seq, (cid@, Some(token))),
            !peer_has_seq(old(self).entries(), seq),
            // An ID is left unused, unless the new one is the one now sent with.
            final(self).current_spec() != seq ==> exists|i: int| 0 <= i < final(self).entries().len() && !(#[trigger] final(self).entries()[i]).3,
            cids_step(old(self).entries(), old(self).received_cids(), final(self).entries(), final(self).received_cids()),
            final(self).entries().len() <= local_limit,
            final(self).largest_rpt_spec() == if rpt > old(self).largest_rpt_spec() {
                rpt
            } else {
                old(self).largest_rpt_spec()
            },
            forall|s: u64| #[trigger]
                peer_has_seq(final(self).entries(), s) <==> (s == seq || (peer_has_seq(
                    old(self).entries(),
                    s,
                ) && s >= rpt)),
            forall|c: Seq<u8>| #[trigger]
                peer_has_cid(final(self).entries(), c) ==> c == cid@ || peer_has_cid(
                    old(self).entries(),
                    c,
                ),
            final(self).largest_rpt_spec() == old(self).largest_rpt_spec() ==> forall|
                c: Seq<u8>,
            | #[trigger]
                peer_has_cid(old(self).entries(), c) ==> peer_has_cid(final(self).entries(), c),
            rpt_applied(*old(self), *final(self), seq, cid@, token@, rpt),
            ev_kept(*old(self), *final(self)),
    {
        // The callees' contracts carry every fact used here; `wf_parts`'s quantifiers over
        // four entry lists are never unfolded.
        hide(PeerCids::wf_parts);
        proof {
            if k > 0 {
                reveal(PeerCids::wf_parts);
                assert(self.active@[0].0 >= self.largest_rpt);
            }
        }
        let ghost e0 = self.active@;
        let ghost cur0 = self.current;
        self.retire_prefix(k, rpt, Tracked(bud));
        let ghost m = *self;
        let ghost e1 = self.active@;
        proof {
            lemma_skip_membership(e0, k as int, rpt, seq, cid@, token@);
        }
        self.insert_entry(seq, cid, token, Tracked(bud));
        let ghost e2 = self.active@;
        self.fix_current(Tracked(bud));
        proof {
            let e3 = self.active@;
            let w = choose|w: int| 0 <= w < e2.len() && same_at(#[trigger] e2[w], seq, cid@, token@);
            assert(same_at(e3[w], seq, cid@, token@));
            if self.current != seq {
                assert(!peer_has_seq(e0, seq)) by {
                    if peer_has_seq(e0, seq) {
                        let x = choose|x: int| 0 <= x < e0.len() && (#[trigger] e0[x]).0 == seq;
                        assert(same_at(e0[x], seq, cid@, token@) || clash_at(e0[x], seq, cid@, token@));
                    }
                }
                assert(!peer_used(e1, seq)) by {
                    if peer_used(e1, seq) {
                        assert(peer_has_seq(e1, seq));
                    }
                }
                assert(!peer_used(e3, seq));
                assert(!e3[w].3);
            }
            assert(peer_has_seq(e3, cur0) <==> peer_has_seq(e1, cur0));
            if k == 0 {
                assert(e1 =~= e0);
            }
            assert forall|s: u64|
                peer_used(e0, s) && peer_has_seq(e3, s) implies peer_used(e3, s) by {
                assert(peer_has_seq(e0, s));
            }
            assert(!peer_has_seq(e0, seq)) by {
                if peer_has_seq(e0, seq) {
                    let x = choose|x: int| 0 <= x < e0.len() && (#[trigger] e0[x]).0 == seq;
                    assert(same_at(e0[x], seq, cid@, token@) || clash_at(e0[x], seq, cid@, token@));
                }
            }
            lemma_went_skip(e0, k as int);
            lemma_went_trans(e0, e1, e2);
            lemma_went_trans(e0, e2, e3);
            lemma_entries_survive(*old(self), *self, seq, cid@, token@);
            lemma_ev_kept_same(*old(self), m, *self);
        }
    }

    /// An exact repeat whose Retire Prior To increases the largest one: retire every active
    /// seq below `rpt` and fix `current`; the repeated entry (seq >= rpt) stays (§5.1.2).
    fn repeat_raise(
        &mut self,
        k: usize,
        rpt: u64,
        Ghost(seq): Ghost<u64>,
        Ghost(c): Ghost<Seq<u8>>,
        Ghost(t): Ghost<Seq<u8>>,
        Tracked(bud): Tracked<&mut Budget>,
    )
        requires
            old(self).wf(),
            old(bud).n() >= c_pc_prefix() + c_pc_walk() + 1,
            rpt <= seq,
            rpt <= VARINT_MAX,
            peer_same(old(self).active@, seq, c, t),
            rpt > old(self).largest_rpt,
            k == count_below(old(self).active@, rpt),
            k <= old(self).active@.len(),
            forall|j: int| 0 <= j < k ==> (#[trigger] old(self).active@[j]).0 < rpt,
            forall|j: int|
                k <= j < old(self).active@.len() ==> (#[trigger] old(self).active@[j]).0 >= rpt,
        ensures
            final(self).acked() == old(self).acked(),
            final(bud).asked() <= old(bud).asked(),
            old(bud).n() - final(bud).n() <= c_pc_prefix() + c_pc_walk() + 1,
            final(self).wf(),
            final(self).largest_rpt == rpt,
            peer_same(final(self).active@, seq, c, t),
            forall|s: u64| #[trigger]
                peer_has_seq(final(self).active@, s) <==> (peer_has_seq(old(self).active@, s) && s
                    >= rpt),
            forall|x: Seq<u8>| #[trigger]
                peer_has_cid(final(self).active@, x) ==> peer_has_cid(old(self).active@, x),
            final(self).active@.len() <= old(self).active@.len(),
            final(self).retire_pending_spec() == old(self).retire_pending_spec() + seq_range(
                old(self).largest_rpt,
                rpt,
            ),
            final(self).retire_unacked == old(self).retire_unacked,
            final(self).zero_len == old(self).zero_len,
            final(self).received == old(self).received,
            ev_kept(*old(self), *final(self)),
            peer_has_seq(final(self).active@, old(self).current) ==> final(self).current == old(
                self).current,
            !peer_has_seq(final(self).active@, old(self).current) ==> forall|s: u64|
                peer_has_seq(final(self).active@, s) ==> final(self).current <= s,
            forall|s: u64| #[trigger]
                peer_used(final(self).active@, s) ==> peer_used(old(self).active@, s) || s
                    == final(self).current,
            forall|s: u64|
                #![trigger peer_used(old(self).active@, s)]
                #![trigger peer_used(final(self).active@, s)]
                peer_used(old(self).active@, s) && peer_has_seq(final(self).active@, s) ==> peer_used(
                    final(self).active@,
                    s,
                ),
            went_kept(old(self).active@, final(self).active@),
    {
        // The callees' contracts and the two lemmas below carry every fact used here.
        hide(PeerCids::wf_parts);
        hide(peer_has_seq);
        hide(peer_has_cid);
        hide(peer_used);
        hide(peer_same);
        let ghost e0 = self.active@;
        self.retire_prefix(k, rpt, Tracked(bud));
        let ghost m = *self;
        let ghost e1 = self.active@;
        proof {
            lemma_skip_membership(e0, k as int, rpt, seq, c, t);
            lemma_same_kept(e0, k as int, rpt, seq, c, t);
        }
        self.fix_current(Tracked(bud));
        proof {
            lemma_ev_kept_same(*old(self), m, *self);
            lemma_same_marked(e1, self.active@, seq, c, t);
            lemma_went_skip(e0, k as int);
            lemma_went_trans(e0, e1, self.active@);
            assert forall|s: u64|
                #![trigger peer_used(e0, s)]
                #![trigger peer_used(self.active@, s)]
                peer_used(e0, s) && peer_has_seq(self.active@, s) implies peer_used(self.active@, s) by {
                assert(peer_has_seq(e1, s));
                assert(peer_used(e1, s));
            }
            assert(peer_has_seq(self.active@, old(self).current) == peer_has_seq(e1, old(self).current));
        }
    }

    /// A repeat of the evicted CID `seq` whose Retire Prior To increases the largest one: as `repeat_raise`, on the
    /// entries that are left.
    fn gone_raise(&mut self, k: usize, rpt: u64, Ghost(seq): Ghost<u64>, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(bud).n() >= c_pc_prefix() + c_pc_walk() + 1,
            old(self).wf(),
            old(self).evicted(seq),
            old(self).largest_rpt < rpt <= seq,
            rpt <= VARINT_MAX,
            k <= old(self).active@.len(),
            forall|j: int| 0 <= j < k ==> (#[trigger] old(self).active@[j]).0 < rpt,
            forall|j: int|
                k <= j < old(self).active@.len() ==> (#[trigger] old(self).active@[j]).0 >= rpt,
        ensures
            final(self).acked() == old(self).acked(),
            final(bud).asked() <= old(bud).asked(),
            old(bud).n() - final(bud).n() <= c_pc_prefix() + c_pc_walk() + 1,
            final(self).wf(),
            cids_raised(*old(self), *final(self), rpt),
            entries_survive(old(self).entries(), final(self).entries()),
            cids_step(old(self).entries(), old(self).received_cids(), final(self).entries(), final(self).received_cids()),
            peer_has_seq(final(self).entries(), old(self).current_spec()) ==> final(self).current_spec() == old(self).current_spec(),
            forall|s: u64| #[trigger]
                peer_used(final(self).entries(), s) ==> peer_used(old(self).entries(), s) || s == final(self).current_spec(),
            ev_kept(*old(self), *final(self)),
    {
        hide(PeerCids::wf_parts);
        hide(peer_has_seq);
        hide(peer_has_cid);
        hide(peer_used);
        let ghost e0 = self.active@;
        proof {
            lemma_above_kept(*self, k as int, rpt, seq);
        }
        self.retire_prefix(k, rpt, Tracked(bud));
        let ghost m = *self;
        let ghost e1 = self.active@;
        proof {
            lemma_skip_membership(e0, k as int, rpt, seq, Seq::empty(), Seq::empty());
        }
        self.fix_current(Tracked(bud));
        proof {
            assert forall|s: u64|
                #![trigger peer_used(e0, s)]
                #![trigger peer_used(self.active@, s)]
                peer_used(e0, s) && peer_has_seq(self.active@, s) implies peer_used(self.active@, s) by {
                assert(peer_has_seq(e1, s));
                assert(peer_used(e1, s));
            }
            assert(peer_has_seq(self.active@, old(self).current) == peer_has_seq(e1, old(self).current));
            lemma_went_skip(e0, k as int);
            lemma_went_trans(e0, e1, self.active@);
            lemma_entries_fewer(*old(self), *self);
            lemma_ev_kept_same(*old(self), m, *self);
        }
    }

    /// Whether the CID `c`, which an evictable path sends with, can be retired with it: a later CID and another used
    /// one stay, and there is room for the RETIRE_CONNECTION_ID.
    pub open spec fn evict_fits(&self, c: Seq<u8>) -> bool {
        &&& self.evict_room()
        &&& exists|i: int| #[trigger] evictable_at(self.entries(), i, c)
    }

    /// Fewer than `EVICT_RETIRE_CAP` RETIRE_CONNECTION_IDs of evicted paths are owed or unacknowledged, and fewer than
    /// `EVICT_GONE_CAP` ranges of their sequence numbers are kept.
    pub closed spec fn evict_room(&self) -> bool {
        self.ev.room_spec()
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-5.1.2
    //# An endpoint MUST
    //# NOT forget a connection ID without retiring it, though it MAY choose
    //# to treat having connection IDs in need of retirement that exceed this
    //# limit as a connection error of type CONNECTION_ID_LIMIT_ERROR.
    /// Retires the CID `cid` with the path that used it, if it fits (`evict_fits`; else nothing changes): it leaves the
    /// active ones, a RETIRE_CONNECTION_ID is owed for it, and no late NEW_CONNECTION_ID brings it back.
    /// O(PEER_CID_CAP + EVICT_GONE_CAP).
    pub fn evict_cid(&mut self, cid: &[u8], Tracked(bud): Tracked<&mut Budget>) -> (r: bool)
        requires
            old(self).wf(),
            old(bud).n() >= c_evict_cid(),
        ensures
            final(bud).asked() <= old(bud).asked(),
            old(bud).n() - final(bud).n() <= c_evict_cid(),
            final(self).wf(),
            r == old(self).evict_fits(cid@),
            !r ==> *final(self) == *old(self),
            r ==> cid_evicted(*old(self), *final(self), cid@),
            entries_survive(old(self).entries(), final(self).entries()),
            cids_step(old(self).entries(), old(self).received_cids(), final(self).entries(), final(self).received_cids()),
    {
        let ghost e0 = self.active@;
        proof {
            reveal(rings_of);
            lemma_entries_survive_same(e0);
            lemma_cids_step_same(e0, self.received@);
        }
        assert(self.ev.wf()) by { reveal(ev_ok); }
        tick(Tracked(bud), PEER_CID_CAP * (MAX_CID_LEN as u64 + 2));
        let i = match find_cid(&self.active, cid) {
            Some(i) => i,
            None => return false,
        };
        let j = match other_used(&self.active, i) {
            Some(j) => j,
            None => {
                assert forall|x: int| !#[trigger] evictable_at(e0, x, cid@) by { self.lemma_one_cid(x, i as int); }
                return false;
            },
        };
        if i + 1 >= self.active.len() || !self.ev.room() {
            assert forall|x: int| self.ev.room_spec() implies !#[trigger] evictable_at(e0, x, cid@) by { self.lemma_one_cid(x, i as int); }
            return false;
        }
        assert(evictable_at(e0, i as int, cid@));
        self.evict_entry(i, j, Tracked(bud));
        true
    }

    /// `evict_cid`'s entry `i` goes; the used entry `j` is current if it was.
    fn evict_entry(&mut self, i: usize, j: usize, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(bud).n() >= c_evict_entry(),
            old(self).wf(),
            i + 1 < old(self).active@.len(),
            j < old(self).active@.len(),
            j != i,
            old(self).active@[j as int].3,
            old(self).ev.room_spec(),
        ensures
            final(bud).asked() <= old(bud).asked(),
            old(bud).n() - final(bud).n() <= c_evict_entry(),
            final(self).wf(),
            cid_evicted(*old(self), *final(self), old(self).active@[i as int].1@),
            entries_survive(old(self).entries(), final(self).entries()),
            cids_step(old(self).entries(), old(self).received_cids(), final(self).entries(), final(self).received_cids()),
    {
        let ghost e0 = self.active@;
        proof { reveal(rings_of); }
        assert(self.ev.wf() && e0[i as int].0 <= VARINT_MAX) by { reveal(ev_ok); }
        let keep = self.active.get(j).0;
        // The CID's bytes, freed below.
        tick(Tracked(bud), 1);
        let e = self.active.remove(i, Tracked(bud));
        self.ev.retire(e.0, Tracked(bud));
        if self.current == e.0 {
            self.current = keep;
        }
        proof { lemma_evict_wf(*old(self), *self, i as int, j as int); }
    }

    /// One entry at most has a CID.
    proof fn lemma_one_cid(&self, x: int, i: int)
        requires
            self.wf(),
            0 <= i < self.active@.len(),
        ensures
            0 <= x < self.active@.len() && self.active@[x].1@ == self.active@[i].1@ ==> x == i,
    {
    }

    /// The index of the entry with sequence number `current`.
    fn current_idx(&self, Tracked(bud): Tracked<&mut Budget>) -> (r: usize)
        requires
            self.wf(),
            old(bud).n() >= c_pc_walk(),
        ensures
            final(bud).asked() <= old(bud).asked(),
            old(bud).n() - final(bud).n() <= c_pc_walk(),
            r < self.active@.len(),
            self.active@[r as int].0 == self.current,
            self.active@[r as int].3,
    {
        proof { reveal(rings_of); }
        let mut i: usize = 0;
        while i < self.active.len()
            invariant
                bud.asked() <= old(bud).asked(),
                self.rings_ok(),
                i <= self.active@.len(),
                peer_used(self.active@, self.current),
                peer_sorted(self.active@),
                forall|j: int| 0 <= j < i ==> (#[trigger] self.active@[j]).0 != self.current,
                self.active@.len() <= PEER_CID_CAP,
                old(bud).n() >= c_pc_walk(),
                old(bud).n() - bud.n() == i,
            decreases self.active@.len() - i,
        {
            tick(Tracked(bud), 1);
            proof { reveal(rings_of); }
            if self.active.get(i).0 == self.current {
                proof {
                    let w = choose|w: int|
                        0 <= w < self.active@.len() && (#[trigger] self.active@[w]).0
                            == self.current && self.active@[w].3;
                    if w < i {
                    } else if w > i {
                        assert(self.active@[i as int].0 < self.active@[w].0);
                    }
                }
                return i;
            }
            i = i + 1;
        }
        proof {
            let w = choose|w: int|
                0 <= w < self.active@.len() && (#[trigger] self.active@[w]).0 == self.current
                    && self.active@[w].3;
            assert(self.active@[w].0 != self.current);
        }
        0
    }

    /// The CID we send with on the handshake path.
    pub fn current(&self, Tracked(bud): Tracked<&mut Budget>) -> (r: &[u8])
        requires
            self.wf(),
            old(bud).n() >= c_pc_walk(),
        ensures
            final(bud).asked() <= old(bud).asked(),
            old(bud).n() - final(bud).n() <= c_pc_walk(),
            exists|i: int|
                0 <= i < self.entries().len() && (#[trigger] self.entries()[i]).0
                    == self.current_spec() && self.entries()[i].3 && r@ == self.entries()[i].1@,
            peer_has_cid(self.entries(), r@),
    {
        proof { reveal(rings_of); }
        let i = self.current_idx(Tracked(bud));
        assert(self.entries()[i as int].0 == self.current_spec() && self.entries()[i as int].3);
        self.active.get(i).1.as_slice()
    }

    /// The current one is the only entry of its sequence number (`current`'s `cur`).
    pub proof fn lemma_current_only(&self, cur: Seq<u8>)
        requires
            peer_sorted(self.entries()),
            exists|i: int|
                0 <= i < self.entries().len() && (#[trigger] self.entries()[i]).0
                    == self.current_spec() && self.entries()[i].3 && cur == self.entries()[i].1@,
        ensures
            forall|i: int| 0 <= i < self.entries().len() && (#[trigger] self.entries()[i]).0 == self.current_spec()
                ==> self.entries()[i].1@ == cur,
    {
        let (e, now) = (self.entries(), self.current_spec());
        let w = choose|w: int| 0 <= w < e.len() && (#[trigger] e[w]).0 == now && e[w].3 && cur == e[w].1@;
        assert forall|i: int| 0 <= i < e.len() && (#[trigger] e[i]).0 == now implies e[i].1@ == cur by {
            if i < w {
                assert(e[i].0 < e[w].0);
            } else if w < i {
                assert(e[w].0 < e[i].0);
            }
        }
    }

    pub fn largest_rpt(&self) -> (r: u64)
        ensures
            r == self.largest_rpt_spec(),
    {
        self.largest_rpt
    }

    /// `is_active` outside a budget: at most `PEER_CID_CAP` compares, for a caller that takes none (`Connection::drop_dcid`).
    pub fn holds(&self, cid: &[u8]) -> (r: bool)
        requires
            self.wf(),
        ensures
            r ==> peer_has_cid(self.entries(), cid@),
    {
        proof { reveal(rings_of); }
        let mut i: usize = 0;
        while i < self.active.len()
            invariant
                self.rings_ok(),
                i <= self.active@.len(),
            decreases self.active@.len() - i,
        {
            proof { reveal(rings_of); }
            if eq_bytes(self.active.get(i).1.as_slice(), cid) {
                proof {
                    assert(self.entries()[i as int].1@ == cid@);
                }
                return true;
            }
            i = i + 1;
        }
        false
    }

    /// Whether `cid` is one of the peer's active CIDs (3d2 rewrites any stored destination CID
    /// that is no longer active, §5.1.2 "MUST stop using").
    pub fn is_active(&self, cid: &[u8], Tracked(bud): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(bud).n() >= c_pc_walk(),
        ensures
            final(bud).asked() <= old(bud).asked(),
            old(bud).n() - final(bud).n() <= c_pc_walk(),
            r == self.is_active_spec(cid),
    {
        proof { reveal(rings_of); }
        let mut i: usize = 0;
        while i < self.active.len()
            invariant
                bud.asked() <= old(bud).asked(),
                self.rings_ok(),
                i <= self.active@.len(),
                forall|j: int| 0 <= j < i ==> (#[trigger] self.active@[j]).1@ != cid@,
                self.active@.len() <= PEER_CID_CAP,
                old(bud).n() >= c_pc_walk(),
                old(bud).n() - bud.n() == i,
            decreases self.active@.len() - i,
        {
            tick(Tracked(bud), 1);
            proof { reveal(rings_of); }
            if eq_bytes(self.active.get(i).1.as_slice(), cid) {
                return true;
            }
            i = i + 1;
        }
        false
    }

    /// The RETIRE_CONNECTION_ID frame owed first.
    pub fn pending_retire(&self) -> (r: Option<Frame>)
        requires
            self.wf(),
        ensures
            (r is None) == (!self.retire_ready() && self.evict_pending_spec().len() == 0),
            r matches Some(f) ==> frame_wf(f@) && f@ == SpecFrame::RetireConnectionId(
                if self.retire_ready() { self.retire_pending_spec()[0] } else { self.evict_pending_spec()[0] },
            ),
            r matches Some(f) ==> self.may_retire(f@->RetireConnectionId_0),
    {
        proof { reveal(rings_of); reveal(ev_ok); }
        proof { reveal(owed_of); }
        if self.retire_again.len() > 0 {
            assert(self.retire_pending_spec()[0] == self.retire_again@[0]);
            Some(Frame::RetireConnectionId(*self.retire_again.get(0)))
        } else if self.retire_next < self.largest_rpt && self.retire_unacked.len() < RETIRE_SLOTS {
            assert(self.retire_pending_spec()[0] == self.retire_next);
            Some(Frame::RetireConnectionId(self.retire_next))
        } else {
            match self.ev.first() {
                Some(s) => Some(Frame::RetireConnectionId(s)),
                None => None,
            }
        }
    }

    /// The frame from `pending_retire` was put in a packet: it now awaits acknowledgment.
    pub fn commit_retire(&mut self)
        requires
            old(self).wf(),
        ensures
            final(self).acked() == old(self).acked(),
            final(self).wf(),
            !old(self).retire_ready() && old(self).evict_pending_spec().len() == 0 ==> *final(self) == *old(self),
            !old(self).retire_ready() ==> {
                &&& final(self).retire_pending_spec() == old(self).retire_pending_spec()
                &&& final(self).retire_unacked_spec() == old(self).retire_unacked_spec()
            },
            !old(self).retire_ready() && old(self).evict_pending_spec().len() > 0 ==> {
                &&& final(self).evict_pending_spec() == old(self).evict_pending_spec().drop_first()
                &&& final(self).evict_unacked_spec() == old(self).evict_unacked_spec().push(old(self).evict_pending_spec()[0])
            },
            old(self).retire_ready() ==> ev_kept(*old(self), *final(self)),
            old(self).retire_ready() ==> {
                &&& final(self).retire_pending_spec() == old(self).retire_pending_spec().drop_first()
                &&& final(self).retire_unacked_spec() == old(self).retire_unacked_spec().push(
                    old(self).retire_pending_spec()[0],
                )
            },
            final(self).entries() == old(self).entries(),
            final(self).zero_len_spec() == old(self).zero_len_spec(),
            forall|s: u64| #[trigger] final(self).evicted(s) == old(self).evicted(s),
            final(self).received_cids() == old(self).received_cids(),
            final(self).current_spec() == old(self).current_spec(),
            final(self).largest_rpt_spec() == old(self).largest_rpt_spec(),
    {
        proof { reveal(rings_of); }
        let again = self.retire_again.len() > 0;
        assert(self.retire_ready() == (again || self.retire_next < self.largest_rpt && self.retire_unacked@.len() < RETIRE_SLOTS)) by { reveal(owed_of); }
        if !again && !(self.retire_next < self.largest_rpt && self.retire_unacked.len() < RETIRE_SLOTS) {
            proof { reveal(ev_ok); }
            if self.ev.first().is_some() {
                self.ev.commit();
                proof { lemma_ev_moved(*old(self), *self); }
            }
            return;
        }
        let ghost rp0 = self.retire_pending_spec();
        let ghost ru0 = self.retire_unacked@;
        let s = if again {
            self.retire_again.pop_front()
        } else {
            self.retire_next = self.retire_next + 1;
            self.retire_next - 1
        };
        self.retire_unacked.push(s);
        proof {
            let rp = self.retire_pending_spec();
            let ru = self.retire_unacked@;
            assert(rp =~= rp0.drop_first() && s == rp0[0]) by { reveal(owed_of); }
            assert forall|x: u64|
                #![trigger rp.contains(x)]
                #![trigger ru.contains(x)]
                (rp.contains(x) || ru.contains(x)) <==> (rp0.contains(x) || ru0.contains(x)) by {
                if rp.contains(x) {
                    let m = choose|m: int| 0 <= m < rp.len() && rp[m] == x;
                    assert(rp0[m + 1] == x);
                }
                if ru.contains(x) {
                    let m = choose|m: int| 0 <= m < ru.len() && ru[m] == x;
                    if m < ru0.len() {
                        assert(ru0[m] == x);
                    } else {
                        assert(rp0[0] == x);
                    }
                }
                if rp0.contains(x) {
                    let m = choose|m: int| 0 <= m < rp0.len() && rp0[m] == x;
                    if m == 0 {
                        assert(ru[ru0.len() as int] == x);
                    } else {
                        assert(rp[m - 1] == x);
                    }
                }
                if ru0.contains(x) {
                    let m = choose|m: int| 0 <= m < ru0.len() && ru0[m] == x;
                    assert(ru[m] == x);
                }
            }
            assert forall|x: u64| x < self.largest_rpt implies rp0.contains(x) || ru0.contains(x)
                || self.acked@.contains(x) by {
                assert(old(self).retired(x));
            }
            self.lemma_lists_moved(rp0, ru0);
        }
    }

    /// A packet carrying RETIRE_CONNECTION_ID(`seq`) was lost: owe it again.
    pub fn retire_lost(&mut self, seq: u64, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(bud).n() >= c_pc_retired(),
        ensures
            final(self).acked() == old(self).acked(),
            final(bud).asked() <= old(bud).asked(),
            old(bud).n() - final(bud).n() <= c_pc_retired(),
            final(self).wf(),
            !old(self).retire_unacked_spec().contains(seq) && !old(self).evict_unacked_spec().contains(seq) ==> *final(self) == *old(self),
            !old(self).retire_unacked_spec().contains(seq) ==> {
                &&& final(self).retire_pending_spec() == old(self).retire_pending_spec()
                &&& final(self).retire_unacked_spec() == old(self).retire_unacked_spec()
            },
            !old(self).retire_unacked_spec().contains(seq) && old(self).evict_unacked_spec().contains(seq) ==> {
                &&& final(self).evict_pending_spec() == old(self).evict_pending_spec().push(seq)
                &&& exists|i: int|
                    0 <= i < old(self).evict_unacked_spec().len() && #[trigger] old(self).evict_unacked_spec()[i] == seq
                        && final(self).evict_unacked_spec() == old(self).evict_unacked_spec().remove(i)
            },
            old(self).retire_unacked_spec().contains(seq) ==> ev_kept(*old(self), *final(self)),
            old(self).retire_unacked_spec().contains(seq) ==> {
                &&& owed_again(old(self).retire_pending_spec(), final(self).retire_pending_spec(), seq)
                &&& exists|i: int|
                    0 <= i < old(self).retire_unacked_spec().len() && #[trigger] old(self).retire_unacked_spec()[i] == seq && final(self).retire_unacked_spec()
                        == old(self).retire_unacked_spec().remove(i)
            },
            final(self).entries() == old(self).entries(),
            final(self).zero_len_spec() == old(self).zero_len_spec(),
            forall|s: u64| #[trigger] final(self).evicted(s) == old(self).evicted(s),
            final(self).received_cids() == old(self).received_cids(),
            final(self).current_spec() == old(self).current_spec(),
            final(self).largest_rpt_spec() == old(self).largest_rpt_spec(),
    {
        proof { reveal(rings_of); }
        if let Some(i) = index_of_u64(&self.retire_unacked, seq, Tracked(bud)) {
            let ghost rp0 = self.retire_pending_spec();
            let ghost ru0 = self.retire_unacked@;
            // The push; `remove_b` pays for the entries it shifts.
            tick(Tracked(bud), 1);
            let _ = self.retire_unacked.remove_b(i, Tracked(bud));
            let ghost at = self.retire_again@.len() as int;
            self.retire_again.push(seq);
            proof {
                let rp = self.retire_pending_spec();
                let ru = self.retire_unacked@;
                assert(ru0[i as int] == seq);
                assert(rp =~= rp0.insert(at, seq) && 0 <= at <= rp0.len()) by { reveal(owed_of); }
                assert forall|x: u64|
                    #![trigger rp.contains(x)]
                    #![trigger ru.contains(x)]
                    (rp.contains(x) || ru.contains(x)) <==> (rp0.contains(x) || ru0.contains(x)) by {
                    if rp.contains(x) {
                        let m = choose|m: int| 0 <= m < rp.len() && rp[m] == x;
                        if m != at {
                            assert(rp0[if m < at { m } else { m - 1 }] == x);
                        }
                    }
                    if ru.contains(x) {
                        let m = choose|m: int| 0 <= m < ru.len() && ru[m] == x;
                        let mo = if m < i { m } else { m + 1 };
                        assert(ru0[mo] == x);
                    }
                    if rp0.contains(x) {
                        let m = choose|m: int| 0 <= m < rp0.len() && rp0[m] == x;
                        assert(rp[if m < at { m } else { m + 1 }] == x);
                    }
                    if ru0.contains(x) {
                        let m = choose|m: int| 0 <= m < ru0.len() && ru0[m] == x;
                        if m == i {
                            assert(rp[at] == x);
                        } else {
                            let mn = if m < i { m } else { m - 1 };
                            assert(ru[mn] == x);
                        }
                    }
                }
                assert forall|x: u64| x < self.largest_rpt implies rp0.contains(x) || ru0.contains(x)
                    || self.acked@.contains(x) by {
                    assert(old(self).retired(x));
                }
                self.lemma_lists_moved(rp0, ru0);
            }
        } else {
            proof { reveal(ev_ok); }
            self.ev.settle(seq, true, Tracked(bud));
            proof { lemma_ev_moved(*old(self), *self); }
        }
    }

    /// RETIRE_CONNECTION_ID(`seq`) was acknowledged: the peer has retired it.
    pub fn retire_acked(&mut self, seq: u64, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(bud).n() >= c_pc_retired(),
        ensures
            final(bud).asked() <= old(bud).asked(),
            old(bud).n() - final(bud).n() <= c_pc_retired(),
            final(self).wf(),
            forall|s: u64| #[trigger] final(self).acked().contains(s) ==> old(self).acked().contains(s) || s == seq,
            forall|s: u64| #[trigger] old(self).acked().contains(s) ==> final(self).acked().contains(s),
            forall|s: u64| #[trigger] old(self).retire_unacked_spec().contains(s) ==> final(self).retire_unacked_spec().contains(s)
                || final(self).acked().contains(s),
            !old(self).retire_unacked_spec().contains(seq) && !old(self).evict_unacked_spec().contains(seq) ==> *final(self) == *old(self),
            !old(self).retire_unacked_spec().contains(seq) ==> {
                &&& final(self).retire_pending_spec() == old(self).retire_pending_spec()
                &&& final(self).retire_unacked_spec() == old(self).retire_unacked_spec()
            },
            !old(self).retire_unacked_spec().contains(seq) && old(self).evict_unacked_spec().contains(seq) ==> {
                &&& final(self).evict_pending_spec() == old(self).evict_pending_spec()
                &&& exists|i: int|
                    0 <= i < old(self).evict_unacked_spec().len() && #[trigger] old(self).evict_unacked_spec()[i] == seq
                        && final(self).evict_unacked_spec() == old(self).evict_unacked_spec().remove(i)
            },
            old(self).retire_unacked_spec().contains(seq) ==> ev_kept(*old(self), *final(self)),
            old(self).retire_unacked_spec().contains(seq) ==> {
                &&& final(self).acked() == old(self).acked().insert(seq)
                &&& exists|i: int|
                    0 <= i < old(self).retire_unacked_spec().len() && #[trigger] old(self).retire_unacked_spec()[i] == seq && final(self).retire_unacked_spec()
                        == old(self).retire_unacked_spec().remove(i)
            },
            final(self).retire_pending_spec() == old(self).retire_pending_spec(),
            final(self).entries() == old(self).entries(),
            final(self).zero_len_spec() == old(self).zero_len_spec(),
            forall|s: u64| #[trigger] final(self).evicted(s) == old(self).evicted(s),
            final(self).received_cids() == old(self).received_cids(),
            final(self).current_spec() == old(self).current_spec(),
            final(self).largest_rpt_spec() == old(self).largest_rpt_spec(),
    {
        if let Some(i) = index_of_u64(&self.retire_unacked, seq, Tracked(bud)) {
            let ghost ru0 = self.retire_unacked@;
            let _ = self.retire_unacked.remove_b(i, Tracked(bud));
            self.acked = Ghost(self.acked@.insert(seq));
            proof {
                let ru = self.retire_unacked@;
                assert forall|j: int| 0 <= j < ru.len() implies #[trigger] ru[j]
                    < self.largest_rpt by {
                    let jo = if j < i { j } else { j + 1 };
                    assert(ru[j] == ru0[jo]);
                }
                assert forall|s: u64| #[trigger] self.received@.dom().contains(s) implies peer_has_seq(
                    self.active@,
                    s,
                ) || self.retire_pending_spec().contains(s) || ru.contains(s) || self.acked@.contains(
                    s,
                ) || self.ev.gone_spec(s) by {
                    if s != seq && ru0.contains(s) {
                        let w = choose|w: int| 0 <= w < ru0.len() && ru0[w] == s;
                        assert(w != i);
                        let wn = if w < i { w } else { w - 1 };
                        assert(ru[wn] == s);
                    }
                }
                assert forall|s: u64| #[trigger] ru0.contains(s) implies ru.contains(s) || s == seq by {
                    let w = choose|w: int| 0 <= w < ru0.len() && ru0[w] == s;
                    if s != seq {
                        let wn = if w < i { w } else { w - 1 };
                        assert(ru[wn] == s);
                    }
                }
                assert forall|x: u64| x < self.largest_rpt implies #[trigger] self.retired(x) by {
                    assert(old(self).retired(x));
                    if x != seq && ru0.contains(x) {
                        let w = choose|w: int| 0 <= w < ru0.len() && ru0[w] == x;
                        assert(w != i);
                        let wn = if w < i { w } else { w - 1 };
                        assert(ru[wn] == x);
                    }
                }
            }
        } else {
            proof { reveal(ev_ok); }
            self.ev.settle(seq, false, Tracked(bud));
            proof { lemma_ev_moved(*old(self), *self); }
        }
    }

    /// After moving one sequence number between the retire lists (same multiset of values),
    /// the list conjuncts of `wf` still hold.
    proof fn lemma_lists_moved(&self, rp0: Seq<u64>, ru0: Seq<u64>)
        requires
            self.rings_ok(),
            self.active@.len() <= PEER_CID_CAP,
            1 <= self.active@.len(),
            peer_used(self.active@, self.current),
            peer_sorted(self.active@),
            peer_distinct(self.active@),
            peer_shape(self.active@, self.largest_rpt),
            self.zero_len ==> forall|i: int| 0 <= i < self.active@.len() ==> (#[trigger] self.active@[i]).1@.len() == 0,
            self.largest_rpt <= VARINT_MAX,
            self.retire_unacked.wf() && self.retire_unacked.cap() == RETIRE_SLOTS,
            self.retire_again@.len() + self.retire_unacked@.len() <= RETIRE_SLOTS,
            self.retire_next <= self.largest_rpt,
            self.acked@.finite(),
            rp0.len() + ru0.len() + self.acked@.len() <= self.largest_rpt,
            self.retire_pending_spec().len() + self.retire_unacked@.len() == rp0.len() + ru0.len(),
            forall|i: int| 0 <= i < rp0.len() ==> #[trigger] rp0[i] < self.largest_rpt,
            forall|i: int| 0 <= i < ru0.len() ==> #[trigger] ru0[i] < self.largest_rpt,
            forall|x: u64|
                #![trigger self.retire_pending_spec().contains(x)]
                #![trigger self.retire_unacked@.contains(x)]
                (self.retire_pending_spec().contains(x) || self.retire_unacked@.contains(x)) <==> (
                rp0.contains(x) || ru0.contains(x)),
            forall|i: int|
                0 <= i < self.active@.len() ==> self.received@.dom().contains(
                    (#[trigger] self.active@[i]).0,
                ) && self.received@[self.active@[i].0] == (
                    self.active@[i].1@,
                    self.active@[i].2,
                ),
            forall|s: u64| #[trigger]
                self.received@.dom().contains(s) ==> peer_has_seq(self.active@, s)
                    || rp0.contains(s) || ru0.contains(s) || self.acked@.contains(s) || self.ev.gone_spec(s),
            ev_ok(self.active@, self.ev, self.largest_rpt),
            ev_known(self.ev, self.received@),
            forall|s: u64|
                s < self.largest_rpt ==> rp0.contains(s) || ru0.contains(s) || self.acked@.contains(
                    s,
                ),
            forall|s: u64| #[trigger] self.acked@.contains(s) ==> s < self.largest_rpt,
        ensures
            self.wf(),
    {
        assert forall|x: u64| x < self.largest_rpt implies #[trigger] self.retired(x) by {
            if rp0.contains(x) || ru0.contains(x) {
                assert(self.retire_pending_spec().contains(x) || self.retire_unacked@.contains(x));
            }
        }
        assert forall|i: int| 0 <= i < self.retire_pending_spec().len() implies #[trigger]
            self.retire_pending_spec()[i] < self.largest_rpt by {
            let x = self.retire_pending_spec()[i];
            assert(self.retire_pending_spec().contains(x));
            if rp0.contains(x) {
                let w = choose|w: int| 0 <= w < rp0.len() && rp0[w] == x;
                assert(rp0[w] < self.largest_rpt);
            } else {
                let w = choose|w: int| 0 <= w < ru0.len() && ru0[w] == x;
                assert(ru0[w] < self.largest_rpt);
            }
        }
        assert forall|i: int| 0 <= i < self.retire_unacked@.len() implies #[trigger]
            self.retire_unacked@[i] < self.largest_rpt by {
            let x = self.retire_unacked@[i];
            assert(self.retire_unacked@.contains(x));
            if rp0.contains(x) {
                let w = choose|w: int| 0 <= w < rp0.len() && rp0[w] == x;
                assert(rp0[w] < self.largest_rpt);
            } else {
                let w = choose|w: int| 0 <= w < ru0.len() && ru0[w] == x;
                assert(ru0[w] < self.largest_rpt);
            }
        }
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-10.3.1
    //# An endpoint MUST NOT check for any stateless reset tokens associated
    //# with connection IDs it has not used or for connection IDs that have
    //# been retired.
    //
    //= https://www.rfc-editor.org/rfc/rfc9000#section-10.3.1
    //# When comparing a datagram to stateless reset token values, endpoints
    //# MUST perform the comparison without leaking information about the
    //# value of the token.
    /// `matches_reset`'s answer, asked without a buffer: each token of an ID sent with on `path` against `tail`, in constant
    /// time (`ct_eq_token`). The shell asks it of its connections before it gives one a datagram by its token.
    pub fn takes_reset(&self, tail: &[u8; 16], path: u64) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == reset_match_on(self.entries(), tail@, path),
    {
        proof { reveal(rings_of); }
        let ghost e = self.active@;
        let n = self.active.len();
        let bit = 1u16 << ((path % 16) as u16);
        let mut i: usize = 0;
        while i < n
            invariant
                self.rings_ok(),
                e == self.active@,
                n == e.len(),
                i <= n,
                bit == slot_bit(path),
                forall|j: int| 0 <= j < i ==> !(sent_on((#[trigger] e[j]).4, path) && tok_is(e[j].2, tail@)),
            decreases n - i,
        {
            proof { reveal(rings_of); }
            if self.active.get(i).4 & bit != 0 {
                if let Some(t) = &self.active.get(i).2 {
                    if crate::route::ct_eq_token(t, tail.as_slice()) {
                        assert(sent_on(e[i as int].4, path) && tok_is(e[i as int].2, tail@));
                        return true;
                    }
                }
            }
            i += 1;
        }
        false
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-10.3.1
    //# An endpoint MUST NOT check for any stateless reset tokens associated
    //# with connection IDs it has not used or for connection IDs that have
    //# been retired.
    //
    //= https://www.rfc-editor.org/rfc/rfc9000#section-10.3.1
    //# When comparing a datagram to stateless reset token values, endpoints
    //# MUST perform the comparison without leaking information about the
    //# value of the token.
    /// Whether `tail` (a datagram's last 16 bytes) is the reset token of an active CID we
    /// have sent with on path `path`, which the datagram came by. The tokens are gathered into one flat buffer (copies, branching only on whether
    /// an entry has a token), and the comparison is `reset_scan`, a CT root.
    pub fn matches_reset(&self, tail: &[u8; 16], path: u64) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == reset_match_on(self.entries(), tail@, path),
    {
        proof { reveal(rings_of); }
        let ghost e = self.active@;
        let n = self.active.len();
        assert(n <= PEER_CID_CAP);
        let mut toks: Vec<u8> = Vec::with_capacity(16 * n);
        let mut live: Vec<u8> = Vec::with_capacity(n);
        let z = [0u8; 16];
        let bit = 1u16 << ((path % 16) as u16);
        let mut i: usize = 0;
        while i < n
            invariant
                self.rings_ok(),
                e == self.active@,
                n == e.len() <= PEER_CID_CAP,
                i <= n,
                z@ == Seq::new(16, |k: int| 0u8),
                toks@.len() == 16 * i,
                live@.len() == i,
                forall|j: int|
                    0 <= j < i ==> #[trigger] live@[j] == (if sent_on(e[j].4, path) && e[j].2 is Some { 1u8 } else { 0u8 }),
                bit == slot_bit(path),
                forall|j: int|
                    0 <= j < i && (#[trigger] e[j]).2 is Some ==> toks@.subrange(16 * j, 16 * j + 16)
                        == e[j].2->0@,
            decreases n - i,
        {
            proof { reveal(rings_of); }
            let ghost t0 = toks@;
            match &self.active.get(i).2 {
                Some(t) => {
                    toks.extend_from_slice(t.as_slice());
                    live.push(if self.active.get(i).4 & bit != 0 { 1u8 } else { 0u8 });
                },
                None => {
                    toks.extend_from_slice(z.as_slice());
                    live.push(0u8);
                },
            }
            proof {
                assert forall|j: int| 0 <= j < i + 1 && (#[trigger] e[j]).2 is Some implies toks@.subrange(
                    16 * j,
                    16 * j + 16,
                ) == e[j].2->0@ by {
                    if j < i {
                        assert(toks@.subrange(16 * j, 16 * j + 16) =~= t0.subrange(16 * j, 16 * j + 16));
                    } else {
                        assert(toks@.subrange(16 * j, 16 * j + 16) =~= e[j].2->0@);
                    }
                }
            }
            i += 1;
        }
        let r = reset_scan(toks.as_slice(), live.as_slice(), tail);
        proof {
            if r {
                let j = choose|j: int|
                    0 <= j < live@.len() && live@[j] != 0 && #[trigger] toks@.subrange(16 * j, 16 * j + 16)
                        == tail@;
                assert(sent_on(e[j].4, path) && tok_is(e[j].2, tail@));
            }
            if reset_match_on(e, tail@, path) {
                let j = choose|j: int| 0 <= j < e.len() && sent_on((#[trigger] e[j]).4, path) && tok_is(e[j].2, tail@);
                assert(live@[j] != 0 && toks@.subrange(16 * j, 16 * j + 16) == tail@);
            }
        }
        r
    }

    /// Every token `matches_reset` compares, with the paths its ID was sent on (`PeerEntry`'s mark), copied: the shell
    /// indexes them by path address (RFC 9000 §10.3.1).
    pub fn token_marks(&self) -> (r: TokenMarks)
        requires
            self.wf(),
        ensures
            marks_say(r@, self.entries()),
    {
        proof { reveal(rings_of); }
        let ghost e = self.active@;
        let n = self.active.len();
        assert(n <= PEER_CID_CAP);
        let mut r: TokenMarks = [None; 8];
        let mut i: usize = 0;
        while i < n
            invariant
                self.rings_ok(),
                e == self.active@,
                n == e.len() <= 8,
                i <= n,
                r@.len() == 8,
                forall|j: int| 0 <= j < 8 ==> #[trigger] r@[j] == mark_at(e, j, i as int),
            decreases n - i,
        {
            proof { reveal(rings_of); }
            let x = self.active.get(i);
            match x.2 {
                Some(t) => {
                    r[i] = Some((t, x.4));
                },
                None => {},
            }
            i += 1;
        }
        proof {
            lemma_marks_say(r@, e);
        }
        r
    }

    /// The reset tokens of every active CID we have sent with (registered with the shell).
    pub fn used_tokens(&self) -> (r: CapVec<[u8; 16]>)
        requires
            self.wf(),
        ensures
            r.wf(),
            r.cap() == PEER_CID_CAP,
            r@.len() <= self.entries().len(),
            forall|j: int| 0 <= j < r@.len() ==> reset_match(self.entries(), (#[trigger] r@[j])@),
            forall|i: int|
                0 <= i < self.entries().len() && (#[trigger] self.entries()[i]).4 != 0
                    && self.entries()[i].2 is Some ==> r@.contains(self.entries()[i].2->0),
    {
        proof { reveal(rings_of); }
        let ghost e = self.active@;
        let mut out: CapVec<[u8; 16]> = CapVec::new(PEER_CID_CAP as usize);
        let mut i: usize = 0;
        while i < self.active.len()
            invariant
                self.rings_ok(),
                e == self.active@,
                e.len() <= PEER_CID_CAP,
                out.wf(),
                out.cap() == PEER_CID_CAP,
                i <= e.len(),
                out@.len() <= i,
                forall|j: int| 0 <= j < out@.len() ==> reset_match(e, (#[trigger] out@[j])@),
                forall|m: int|
                    0 <= m < i && (#[trigger] e[m]).4 != 0 && e[m].2 is Some ==> out@.contains(
                        e[m].2->0,
                    ),
            decreases e.len() - i,
        {
            proof { reveal(rings_of); }
            if self.active.get(i).4 != 0 {
                if let Some(t) = self.active.get(i).2 {
                    let ghost o0 = out@;
                    out.push(t);
                    proof {
                        assert(tok_is(e[i as int].2, t@));
                        assert(out@[o0.len() as int] == t);
                        assert forall|m: int|
                            0 <= m < i + 1 && (#[trigger] e[m]).4 != 0 && e[m].2 is Some implies out@.contains(
                            e[m].2->0,
                        ) by {
                            if m < i {
                                let w = choose|w: int| 0 <= w < o0.len() && o0[w] == e[m].2->0;
                                assert(out@[w] == o0[w]);
                            }
                        }
                    }
                }
            }
            i = i + 1;
        }
        out
    }

    /// Whether some active CID is still unused (a fresh one for a new destination, §9.5).
    pub fn has_unused(&self) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == exists|i: int| 0 <= i < self.entries().len() && !(#[trigger] self.entries()[i]).3,
    {
        proof { reveal(rings_of); }
        let mut i: usize = 0;
        while i < self.active.len()
            invariant
                self.rings_ok(),
                i <= self.active@.len(),
                forall|j: int| 0 <= j < i ==> (#[trigger] self.active@[j]).3,
            decreases self.active@.len() - i,
        {
            proof { reveal(rings_of); }
            if !self.active.get(i).3 {
                assert(!self.entries()[i as int].3);
                return true;
            }
            i = i + 1;
        }
        false
    }

    /// Marks the lowest unused active CID used and returns a copy (3d2 gives each new
    /// destination its own CID, §9.5).
    pub fn use_next(&mut self, Tracked(bud): Tracked<&mut Budget>) -> (r: Option<Vec<u8>>)
        requires
            old(self).wf(),
            old(bud).n() >= c_pc_walk(),
        ensures
            final(self).acked() == old(self).acked(),
            final(bud).asked() <= old(bud).asked() + m_cid(),
            old(bud).n() - final(bud).n() <= c_pc_walk(),
            final(self).wf(),
            (r is None) == (forall|i: int|
                0 <= i < old(self).entries().len() ==> (#[trigger] old(self).entries()[i]).3),
            r is None ==> *final(self) == *old(self),
            r is None ==> final(bud).asked() <= old(bud).asked(),
            r matches Some(c) ==> exists|i: int|
                0 <= i < old(self).entries().len() && !(#[trigger] old(self).entries()[i]).3
                    && c@ == old(self).entries()[i].1@ && final(self).entries() == old(self).entries().update(
                    i,
                    (
                        old(self).entries()[i].0,
                        old(self).entries()[i].1,
                        old(self).entries()[i].2,
                        true,
                        old(self).entries()[i].4,
                    ),
                ),
            r matches Some(c) ==> peer_has_cid(final(self).entries(), c@),
            final(self).zero_len_spec() == old(self).zero_len_spec(),
            forall|s: u64| #[trigger] final(self).evicted(s) == old(self).evicted(s),
            final(self).received_cids() == old(self).received_cids(),
            final(self).current_spec() == old(self).current_spec(),
            final(self).largest_rpt_spec() == old(self).largest_rpt_spec(),
            final(self).retire_pending_spec() == old(self).retire_pending_spec(),
            final(self).retire_unacked_spec() == old(self).retire_unacked_spec(),
    {
        proof { reveal(rings_of); }
        let ghost e0 = self.active@;
        let mut i: usize = 0;
        while i < self.active.len()
            invariant
                bud.asked() <= old(bud).asked(),
                self.rings_ok(),
                e0 == self.active@,
                *self == *old(self),
                old(self).wf(),
                i <= e0.len(),
                forall|j: int| 0 <= j < i ==> (#[trigger] e0[j]).3,
                e0.len() <= PEER_CID_CAP,
                old(bud).n() >= c_pc_walk(),
                old(bud).n() - bud.n() == i,
            decreases e0.len() - i,
        {
            tick(Tracked(bud), 1);
            proof { reveal(rings_of); }
            if !self.active.get(i).3 {
                let e = self.active.replace(i, (0u64, Vec::new(), None, false, 0));
                let c = byteq::room::copy_in(e.1.as_slice(), Tracked(Budget::room(bud, m_cid())));
                self.active.set(i, (e.0, e.1, e.2, true, e.4));
                proof {
                    assert(self.rings_ok());
                    let e1 = self.active@;
                    assert(e1 =~= e0.update(i as int, (e.0, e.1, e.2, true, e.4)));
                    lemma_mark_parts(*old(self), *self, i as int);
                    lemma_update_used(e0, i as int, self.largest_rpt);
                    lemma_used_after_mark(e0, i as int);
                    assert(e1[i as int].1@ == c@);
                    assert(peer_has_cid(e1, c@));
                    assert(!old(self).entries()[i as int].3);
                    let w = choose|w: int| 0 <= w < e0.len() && (#[trigger] e0[w]).0 == self.current && e0[w].3;
                    assert(e1[w].0 == self.current && e1[w].3);
                }
                return Some(c);
            }
            i = i + 1;
        }
        assert forall|j: int| 0 <= j < old(self).entries().len() implies (#[trigger] old(self).entries()[j]).3 by {
            assert(e0[j].3);
        }
        None
    }

    /// Marks the active CID `cid` used, if it is one: `use_next` for an ID that a path holds already (`Connection::revive_active`).
    pub fn use_this(&mut self, cid: &[u8], Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(bud).n() >= c_pc_walk(),
        ensures
            final(self).wf(),
            final(bud).asked() <= old(bud).asked(),
            old(bud).n() - final(bud).n() <= c_pc_walk(),
            final(self).entries().len() == old(self).entries().len(),
            forall|i: int| 0 <= i < old(self).entries().len() ==> #[trigger] final(self).entries()[i] == (
                old(self).entries()[i].0,
                old(self).entries()[i].1,
                old(self).entries()[i].2,
                old(self).entries()[i].3 || old(self).entries()[i].1@ == cid@,
                old(self).entries()[i].4,
            ),
            forall|x: Seq<u8>| #[trigger] peer_has_cid(final(self).entries(), x) == peer_has_cid(old(self).entries(), x),
            final(self).acked() == old(self).acked(),
            final(self).zero_len_spec() == old(self).zero_len_spec(),
            forall|s: u64| #[trigger] final(self).evicted(s) == old(self).evicted(s),
            final(self).received_cids() == old(self).received_cids(),
            final(self).current_spec() == old(self).current_spec(),
            final(self).largest_rpt_spec() == old(self).largest_rpt_spec(),
            final(self).retire_pending_spec() == old(self).retire_pending_spec(),
            final(self).retire_unacked_spec() == old(self).retire_unacked_spec(),
    {
        proof { reveal(rings_of); }
        let ghost e0 = self.active@;
        let ghost s0 = *self;
        let mut i: usize = 0;
        while i < self.active.len()
            invariant
                bud.asked() <= old(bud).asked(),
                self.rings_ok(),
                e0 == self.active@,
                *self == *old(self),
                *old(self) == s0,
                old(self).wf(),
                i <= e0.len(),
                forall|j: int| 0 <= j < i ==> (#[trigger] e0[j]).1@ != cid@ || e0[j].3,
                e0.len() <= PEER_CID_CAP,
                old(bud).n() >= c_pc_walk(),
                old(bud).n() - bud.n() == i,
            decreases e0.len() - i,
        {
            tick(Tracked(bud), 1);
            proof { reveal(rings_of); }
            if !self.active.get(i).3 && eq_bytes(self.active.get(i).1.as_slice(), cid) {
                let e = self.active.replace(i, (0u64, Vec::new(), None, false, 0));
                self.active.set(i, (e.0, e.1, e.2, true, e.4));
                proof {
                    assert(self.rings_ok());
                    let e1 = self.active@;
                    assert(e1 =~= e0.update(i as int, (e.0, e.1, e.2, true, e.4)));
                    lemma_mark_parts(s0, *self, i as int);
                    lemma_update_used(e0, i as int, self.largest_rpt);
                    lemma_used_after_mark(e0, i as int);
                    let w = choose|w: int| 0 <= w < e0.len() && (#[trigger] e0[w]).0 == self.current && e0[w].3;
                    assert(e1[w].0 == self.current && e1[w].3);
                    assert(peer_distinct(e0));
                    assert forall|j: int| 0 <= j < e0.len() implies #[trigger] e1[j] == (e0[j].0, e0[j].1, e0[j].2, e0[j].3 || e0[j].1@ == cid@, e0[j].4) by {
                        if j != i && e0[j].1@ == cid@ {
                            assert(e0[j].1@ != e0[i as int].1@);
                        }
                    }
                }
                return;
            }
            i = i + 1;
        }
        proof {
            assert forall|j: int| 0 <= j < e0.len() implies #[trigger] self.active@[j] == (e0[j].0, e0[j].1, e0[j].2, e0[j].3 || e0[j].1@ == cid@, e0[j].4) by {}
        }
    }
}

impl PeerCids {
    //= https://www.rfc-editor.org/rfc/rfc9000#section-10.3.1
    //# An endpoint MUST NOT check for any stateless reset tokens associated
    //# with connection IDs it has not used or for connection IDs that have
    //# been retired.
    /// A datagram went out under `cid` on path `path`: from now on its reset token counts from there.
    pub fn mark_sent(&mut self, cid: &[u8], path: u64, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(bud).n() >= c_pc_walk(),
        ensures
            final(bud).asked() <= old(bud).asked(),
            old(bud).n() - final(bud).n() <= c_pc_walk(),
            final(self).wf(),
            marked_sent(old(self).entries(), final(self).entries(), cid@, path),
            Self::but_marks(*old(self), *final(self)),
    {
        proof { reveal(rings_of); }
        let ghost e0 = self.active@;
        let bit = 1u16 << ((path % 16) as u16);
        let mut i: usize = 0;
        while i < self.active.len()
            invariant
                bud.asked() <= old(bud).asked(),
                self.wf(),
                old(self).wf(),
                e0 == old(self).active@,
                self.active@.len() == e0.len() <= PEER_CID_CAP,
                i <= e0.len(),
                *self == (PeerCids { active: self.active, ..*old(self) }),
                bit == slot_bit(path),
                forall|j: int| 0 <= j < e0.len() ==> #[trigger] self.active@[j] == (
                    e0[j].0, e0[j].1, e0[j].2, e0[j].3, if j < i && e0[j].1@ == cid@ { e0[j].4 | bit } else { e0[j].4 }),
                old(bud).n() >= c_pc_walk(),
                old(bud).n() - bud.n() == i,
            decreases e0.len() - i,
        {
            tick(Tracked(bud), 1);
            proof { reveal(rings_of); }
            if eq_bytes(self.active.get(i).1.as_slice(), cid) {
                let ghost s0 = *self;
                let e = self.active.replace(i, (0u64, Vec::new(), None, false, 0));
                self.active.set(i, (e.0, e.1, e.2, e.3, e.4 | bit));
                proof {
                    assert(self.active@ =~= s0.active@.update(i as int, (e.0, e.1, e.2, e.3, e.4 | bit)));
                    assert(self.rings_ok());
                    lemma_sent_wf(s0, *self, i as int, e.4 | bit);
                }
            }
            i = i + 1;
        }
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-10.3.1
    //# The endpoint
    //# identifies a received datagram as a Stateless Reset by comparing the
    //# last 16 bytes of the datagram with all stateless reset tokens
    //# associated with the remote address on which the datagram was
    //# received.
    /// Path `path`'s slot is given to another address: no ID counts as sent with on it any more (else the new address would take the old one's tokens).
    pub fn unmark_slot(&mut self, path: u64, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(bud).n() >= c_pc_walk(),
        ensures
            final(bud).asked() <= old(bud).asked(),
            old(bud).n() - final(bud).n() <= c_pc_walk(),
            final(self).wf(),
            slot_unmarked(old(self).entries(), final(self).entries(), path),
            Self::but_marks(*old(self), *final(self)),
    {
        proof { reveal(rings_of); }
        let ghost e0 = self.active@;
        let keep = !(1u16 << ((path % 16) as u16));
        let mut i: usize = 0;
        while i < self.active.len()
            invariant
                bud.asked() <= old(bud).asked(),
                self.wf(),
                old(self).wf(),
                e0 == old(self).active@,
                self.active@.len() == e0.len() <= PEER_CID_CAP,
                i <= e0.len(),
                *self == (PeerCids { active: self.active, ..*old(self) }),
                keep == !slot_bit(path),
                forall|j: int| 0 <= j < e0.len() ==> #[trigger] self.active@[j] == (
                    e0[j].0, e0[j].1, e0[j].2, e0[j].3, if j < i { e0[j].4 & !slot_bit(path) } else { e0[j].4 }),
                old(bud).n() >= c_pc_walk(),
                old(bud).n() - bud.n() == i,
            decreases e0.len() - i,
        {
            tick(Tracked(bud), 1);
            proof { reveal(rings_of); }
            let ghost s0 = *self;
            let e = self.active.replace(i, (0u64, Vec::new(), None, false, 0));
            self.active.set(i, (e.0, e.1, e.2, e.3, e.4 & keep));
            proof {
                assert(self.active@ =~= s0.active@.update(i as int, (e.0, e.1, e.2, e.3, e.4 & keep)));
                assert(self.rings_ok());
                lemma_sent_wf(s0, *self, i as int, e.4 & keep);
            }
            i = i + 1;
        }
    }

    /// `n` is `o` but for its entries' marks.
    pub closed spec fn but_marks(o: PeerCids, n: PeerCids) -> bool {
        n == (PeerCids { active: n.active, ..o })
    }

    pub proof fn lemma_but_marks(o: PeerCids, n: PeerCids, c: Seq<u8>, p: u64)
        requires
            Self::but_marks(o, n),
            marked_sent(o.entries(), n.entries(), c, p),
        ensures
            n.zero_len_spec() == o.zero_len_spec(),
            n.current_spec() == o.current_spec(),
            n.largest_rpt_spec() == o.largest_rpt_spec(),
            n.retire_pending_spec() == o.retire_pending_spec(),
            n.retire_unacked_spec() == o.retire_unacked_spec(),
            n.received_cids() == o.received_cids(),
            n.acked() == o.acked(),
            n.evict_pending_spec() == o.evict_pending_spec(),
            n.evict_unacked_spec() == o.evict_unacked_spec(),
            n.retires_owed() == o.retires_owed(),
            forall|s: u64| #[trigger] n.evicted(s) == o.evicted(s),
            forall|s: u64| #[trigger] n.retired(s) == o.retired(s),
            forall|s: u64| #[trigger] n.may_retire(s) == o.may_retire(s),
            forall|x: Seq<u8>| #[trigger] peer_has_cid(n.entries(), x) == peer_has_cid(o.entries(), x),
            forall|s: u64| #[trigger] peer_has_seq(n.entries(), s) == peer_has_seq(o.entries(), s),
            forall|s: u64| #[trigger] peer_used(n.entries(), s) == peer_used(o.entries(), s),
    {
        lemma_same_ids(o.entries(), n.entries());
    }
}

/// The same numbers, IDs and used marks.
proof fn lemma_same_ids(a: Seq<PeerEntry>, b: Seq<PeerEntry>)
    requires
        a.len() == b.len(),
        forall|i: int| 0 <= i < a.len() ==> (#[trigger] b[i]).0 == a[i].0 && b[i].1 == a[i].1 && b[i].3 == a[i].3,
    ensures
        forall|x: Seq<u8>| #[trigger] peer_has_cid(b, x) == peer_has_cid(a, x),
        forall|s: u64| #[trigger] peer_has_seq(b, s) == peer_has_seq(a, s),
        forall|s: u64| #[trigger] peer_used(b, s) == peer_used(a, s),
{
    assert forall|x: Seq<u8>| #[trigger] peer_has_cid(b, x) == peer_has_cid(a, x) by {
        if peer_has_cid(a, x) {
            let i = choose|i: int| 0 <= i < a.len() && (#[trigger] a[i]).1@ == x;
            assert(b[i].1@ == x);
        }
        if peer_has_cid(b, x) {
            let i = choose|i: int| 0 <= i < b.len() && (#[trigger] b[i]).1@ == x;
            assert(a[i].1@ == x);
        }
    }
    assert forall|s: u64| #[trigger] peer_has_seq(b, s) == peer_has_seq(a, s) by {
        if peer_has_seq(a, s) {
            let i = choose|i: int| 0 <= i < a.len() && (#[trigger] a[i]).0 == s;
            assert(b[i].0 == s);
        }
        if peer_has_seq(b, s) {
            let i = choose|i: int| 0 <= i < b.len() && (#[trigger] b[i]).0 == s;
            assert(a[i].0 == s);
        }
    }
    assert forall|s: u64| #[trigger] peer_used(b, s) == peer_used(a, s) by {
        if peer_used(a, s) {
            let i = choose|i: int| 0 <= i < a.len() && (#[trigger] a[i]).0 == s && a[i].3;
            assert(b[i].0 == s && b[i].3);
        }
        if peer_used(b, s) {
            let i = choose|i: int| 0 <= i < b.len() && (#[trigger] b[i]).0 == s && b[i].3;
            assert(a[i].0 == s && a[i].3);
        }
    }
}

/// Marking entry `i` as sent with keeps `wf`.
proof fn lemma_sent_wf(a: PeerCids, b: PeerCids, i: int, m: u16)
    requires
        a.wf(),
        0 <= i < a.active@.len(),
        b == (PeerCids { active: b.active, ..a }),
        b.active@ == a.active@.update(i, (a.active@[i].0, a.active@[i].1, a.active@[i].2, a.active@[i].3, m)),
        b.rings_ok(),
    ensures
        b.wf(),
{
    let (e0, e1) = (a.active@, b.active@);
    assert forall|j: int| 0 <= j < e0.len() implies (#[trigger] e1[j]).0 == e0[j].0 && e1[j].1 == e0[j].1 && e1[j].2 == e0[j].2 && e1[j].3 == e0[j].3 by {}
    lemma_same_ids(e0, e1);
    lemma_ev_same(e0, e1, a.ev, a.largest_rpt);
    assert forall|x: u64| x < b.largest_rpt implies #[trigger] b.retired(x) by {
        assert(a.retired(x));
    }
}

/// Unchanged entries survive.
proof fn lemma_entries_survive_same(e: Seq<PeerEntry>)
    requires
        peer_sorted(e),
        peer_distinct(e),
    ensures
        entries_survive(e, e),
{
    assert forall|i: int, j: int| 0 <= i < e.len() && 0 <= j < e.len() implies {
        &&& (#[trigger] e[i]).0 == (#[trigger] e[j]).0 ==> e[j].1@ == e[i].1@ && (e[i].3 ==> e[j].3)
        &&& e[i].1@ == e[j].1@ ==> e[i].0 == e[j].0
    } by {
        if i < j {
            assert(e[i].0 < e[j].0);
            assert(e[i].1@ != e[j].1@);
        } else if j < i {
            assert(e[j].0 < e[i].0);
            assert(e[j].1@ != e[i].1@);
        }
    }
}

/// Nothing moved.
proof fn lemma_cids_step_same(e: Seq<PeerEntry>, rc: Map<u64, (Seq<u8>, Option<[u8; 16]>)>)
    ensures
        cids_step(e, rc, e, rc),
{
    reveal(cids_step);
    assert forall|j: int| 0 <= j < e.len() implies entry_from(e, #[trigger] e[j]) by {}
}

/// `lemma_entries_survive`'s part on `received`: a new sequence number at or above the largest Retire Prior To was never
/// recorded, since every recorded one that is no longer active is below it.
proof fn lemma_cids_step(o: PeerCids, n: PeerCids, seq: u64)
    requires
        o.wf(),
        n.wf(),
        forall|s: u64| #[trigger] peer_has_seq(n.active@, s) ==> peer_has_seq(o.active@, s) || s == seq,
        forall|s: u64|
            #![trigger peer_used(o.active@, s)]
            #![trigger peer_used(n.active@, s)]
            peer_used(o.active@, s) && peer_has_seq(n.active@, s) ==> peer_used(n.active@, s),
        went_kept(o.active@, n.active@),
        n.received@ == o.received@ && peer_has_seq(o.active@, seq) || (!peer_has_seq(o.active@, seq) && seq >= o.largest_rpt && !o.evicted(seq) && exists|v: (Seq<u8>, Option<[u8; 16]>)|
            n.received@ == #[trigger] o.received@.insert(seq, v)),
    ensures
        cids_step(o.active@, o.received@, n.active@, n.received@),
{
    reveal(cids_step);
    let (e0, e1) = (o.active@, n.active@);
    if !peer_has_seq(e0, seq) {
        assert(!o.received@.dom().contains(seq)) by {
            if o.received@.dom().contains(seq) {
                if o.retire_pending_spec().contains(seq) {
                    let i = choose|i: int| 0 <= i < o.retire_pending_spec().len() && o.retire_pending_spec()[i] == seq;
                    assert(o.retire_pending_spec()[i] < o.largest_rpt);
                }
                if o.retire_unacked@.contains(seq) {
                    let i = choose|i: int| 0 <= i < o.retire_unacked@.len() && o.retire_unacked@[i] == seq;
                    assert(o.retire_unacked@[i] < o.largest_rpt);
                }
                reveal(ev_ok);
                assert(o.acked@.contains(seq) || o.ev.gone_spec(seq));
            }
        }
    }
    assert forall|j: int| 0 <= j < e1.len() implies entry_from(e0, #[trigger] e1[j]) || !o.received@.dom().contains(e1[j].0) && e1[j].4 == 0 by {
        let s = e1[j].0;
        assert(peer_has_seq(e1, s));
        lemma_went_at(e0, e1, j);
        if peer_has_seq(e0, s) {
            let i = choose|i: int| 0 <= i < e0.len() && (#[trigger] e0[i]).0 == s;
            assert(o.received@[s] == (e0[i].1@, e0[i].2));
            assert(n.received@[s] == (e1[j].1@, e1[j].2));
            if e0[i].3 {
                assert(peer_used(e0, s));
                let w = choose|w: int| 0 <= w < e1.len() && (#[trigger] e1[w]).0 == s && e1[w].3;
                if w < j {
                    assert(e1[w].0 < e1[j].0);
                } else if j < w {
                    assert(e1[j].0 < e1[w].0);
                }
            }
        }
    }
}

/// `n` is `o` after a NEW_CONNECTION_ID{seq, c, t} that did not clash: `received` carries the CIDs.
proof fn lemma_entries_survive(o: PeerCids, n: PeerCids, seq: u64, c: Seq<u8>, t: Seq<u8>)
    requires
        o.wf(),
        n.wf(),
        !peer_clash(o.active@, seq, c, t),
        peer_same(n.active@, seq, c, t),
        forall|s: u64| #[trigger] peer_has_seq(n.active@, s) ==> peer_has_seq(o.active@, s) || s == seq,
        forall|s: u64|
            #![trigger peer_used(o.active@, s)]
            #![trigger peer_used(n.active@, s)]
            peer_used(o.active@, s) && peer_has_seq(n.active@, s) ==> peer_used(n.active@, s),
        went_kept(o.active@, n.active@),
        n.received@ == o.received@ && peer_has_seq(o.active@, seq) || (!peer_has_seq(o.active@, seq) && seq >= o.largest_rpt && !o.evicted(seq) && exists|v: (Seq<u8>, Option<[u8; 16]>)|
            n.received@ == #[trigger] o.received@.insert(seq, v)),
    ensures
        entries_survive(o.active@, n.active@),
        cids_step(o.active@, o.received@, n.active@, n.received@),
{
    let e0 = o.active@;
    let e1 = n.active@;
    lemma_cids_step(o, n, seq);
    assert forall|i: int, j: int| 0 <= i < e0.len() && 0 <= j < e1.len() implies {
        &&& (#[trigger] e0[i]).0 == (#[trigger] e1[j]).0 ==> e1[j].1@ == e0[i].1@ && (e0[i].3 ==> e1[j].3)
        &&& e0[i].1@ == e1[j].1@ ==> e0[i].0 == e1[j].0
    } by {
        // The same sequence number: the same CID, through `received`.
        assert forall|x: int, y: int|
            0 <= x < e0.len() && 0 <= y < e1.len() && e0[x].0 == e1[y].0 implies e1[y].1@ == e0[x].1@ by {
            assert(peer_has_seq(e0, e0[x].0));
            assert(o.received@[e0[x].0] == (e0[x].1@, e0[x].2));
            assert(n.received@[e1[y].0] == (e1[y].1@, e1[y].2));
        }
        if e0[i].0 == e1[j].0 && e0[i].3 {
            let s = e0[i].0;
            assert(peer_used(e0, s));
            assert(peer_has_seq(e1, s));
            let w = choose|w: int| 0 <= w < e1.len() && (#[trigger] e1[w]).0 == s && e1[w].3;
            if w < j {
                assert(e1[w].0 < e1[j].0);
            } else if j < w {
                assert(e1[j].0 < e1[w].0);
            }
        }
        if e0[i].1@ == e1[j].1@ && e0[i].0 != e1[j].0 {
            assert(peer_has_seq(e1, e1[j].0));
            if peer_has_seq(e0, e1[j].0) {
                let x = choose|x: int| 0 <= x < e0.len() && (#[trigger] e0[x]).0 == e1[j].0;
                assert(e1[j].1@ == e0[x].1@);
                if x < i {
                    assert(e0[x].1@ != e0[i].1@);
                } else if i < x {
                    assert(e0[i].1@ != e0[x].1@);
                }
            } else {
                assert(e1[j].0 == seq);
                let w = choose|w: int| 0 <= w < e1.len() && same_at(#[trigger] e1[w], seq, c, t);
                if w < j {
                    assert(e1[w].0 < e1[j].0);
                } else if j < w {
                    assert(e1[j].0 < e1[w].0);
                }
                assert(clash_at(e0[i], seq, c, t));
            }
        }
    }
}

/// Whether NEW_CONNECTION_ID{seq, cid, token} repeats an entry, and whether it clashes with
/// one.
fn match_scan(v: &SmallQ<PeerEntry>, seq: u64, cid: &[u8], token: &[u8; 16], Tracked(bud): Tracked<&mut Budget>) -> (r: (bool, bool))
    requires
        v.wf(),
        old(bud).n() >= v@.len(),
    ensures
        final(bud).asked() <= old(bud).asked(),
        old(bud).n() - final(bud).n() == v@.len(),
        r.0 == peer_same(v@, seq, cid@, token@),
        r.1 == peer_clash(v@, seq, cid@, token@),
{
    let mut same = false;
    let mut clash = false;
    let mut i: usize = 0;
    while i < v.len()
        invariant
            bud.asked() <= old(bud).asked(),
            v.wf(),
            i <= v@.len(),
            same == exists|j: int| 0 <= j < i && same_at(#[trigger] v@[j], seq, cid@, token@),
            clash == exists|j: int| 0 <= j < i && clash_at(#[trigger] v@[j], seq, cid@, token@),
            old(bud).n() >= v@.len(),
            old(bud).n() - bud.n() == i,
        decreases v@.len() - i,
    {
        tick(Tracked(bud), 1);
        let c_eq = eq_bytes(v.get(i).1.as_slice(), cid);
        let t_eq = match v.get(i).2 {
            Some(t) => eq_bytes(t.as_slice(), token.as_slice()),
            None => false,
        };
        let hit_same = v.get(i).0 == seq && c_eq && t_eq;
        let hit_clash = if v.get(i).0 == seq {
            !(c_eq && t_eq)
        } else {
            c_eq || t_eq
        };
        proof {
            assert(t_eq == tok_is(v@[i as int].2, token@));
            assert(hit_same == same_at(v@[i as int], seq, cid@, token@));
            assert(hit_clash == clash_at(v@[i as int], seq, cid@, token@));
        }
        same = same || hit_same;
        clash = clash || hit_clash;
        i = i + 1;
    }
    (same, clash)
}

/// How many entries lie below `rpt`; sorted, they form a prefix.
fn count_prefix(v: &SmallQ<PeerEntry>, rpt: u64, Tracked(bud): Tracked<&mut Budget>) -> (k: usize)
    requires
        v.wf(),
        peer_sorted(v@),
        old(bud).n() >= v@.len(),
    ensures
        final(bud).asked() <= old(bud).asked(),
        old(bud).n() - final(bud).n() == v@.len(),
        k == count_below(v@, rpt),
        k <= v@.len(),
        forall|j: int| 0 <= j < k ==> (#[trigger] v@[j]).0 < rpt,
        forall|j: int| k <= j < v@.len() ==> (#[trigger] v@[j]).0 >= rpt,
{
    let ghost e = v@;
    let mut k: usize = 0;
    let mut i: usize = 0;
    while i < v.len()
        invariant
            bud.asked() <= old(bud).asked(),
            v.wf(),
            e == v@,
            peer_sorted(e),
            i <= e.len(),
            k <= i,
            k == count_below(e.take(i as int), rpt),
            forall|j: int| 0 <= j < k ==> (#[trigger] e[j]).0 < rpt,
            forall|j: int| k <= j < i ==> (#[trigger] e[j]).0 >= rpt,
            old(bud).n() >= e.len(),
            old(bud).n() - bud.n() == i,
        decreases e.len() - i,
    {
        tick(Tracked(bud), 1);
        let s = v.get(i).0;
        proof {
            assert(e.take(i + 1).drop_last() =~= e.take(i as int));
            assert(e.take(i + 1).last() == e[i as int]);
            if s < rpt && k < i {
                assert(e[k as int].0 < e[i as int].0);
            }
        }
        if s < rpt {
            k = k + 1;
        }
        i = i + 1;
    }
    assert(e.take(e.len() as int) =~= e);
    k
}

/// A repeat never clashes (sequence numbers and CIDs and tokens are distinct).
proof fn lemma_same_not_clash(e: Seq<PeerEntry>, s: u64, c: Seq<u8>, t: Seq<u8>)
    requires
        peer_sorted(e),
        peer_distinct(e),
    ensures
        peer_same(e, s, c, t) ==> !peer_clash(e, s, c, t),
{
    if peer_same(e, s, c, t) && peer_clash(e, s, c, t) {
        let i = choose|i: int| 0 <= i < e.len() && same_at(#[trigger] e[i], s, c, t);
        let j = choose|j: int| 0 <= j < e.len() && clash_at(#[trigger] e[j], s, c, t);
        if i < j {
            assert(e[i].0 < e[j].0);
        } else if j < i {
            assert(e[j].0 < e[i].0);
        }
    }
}

/// Dropping the prefix of entries below `rpt` keeps exactly the entries at or above it.
proof fn lemma_skip_membership(e: Seq<PeerEntry>, k: int, rpt: u64, seq: u64, c: Seq<u8>, t: Seq<u8>)
    requires
        0 <= k <= e.len(),
        forall|j: int| 0 <= j < k ==> (#[trigger] e[j]).0 < rpt,
        forall|j: int| k <= j < e.len() ==> (#[trigger] e[j]).0 >= rpt,
    ensures
        forall|s: u64| #[trigger]
            peer_has_seq(e.skip(k), s) <==> peer_has_seq(e, s) && s >= rpt,
        forall|x: Seq<u8>| #[trigger] peer_has_cid(e.skip(k), x) ==> peer_has_cid(e, x),
        forall|s: u64| #[trigger] peer_used(e.skip(k), s) <==> peer_used(e, s) && s >= rpt,
        !peer_clash(e, seq, c, t) ==> !peer_clash(e.skip(k), seq, c, t),
        !peer_has_seq(e, seq) ==> !peer_has_seq(e.skip(k), seq),
        k == 0 ==> e.skip(k) == e,
{
    let r = e.skip(k);
    assert forall|j: int| 0 <= j < r.len() implies #[trigger] r[j] == e[j + k] by {}
    assert forall|s: u64| #[trigger] peer_has_seq(r, s) <==> peer_has_seq(e, s) && s >= rpt by {
        if peer_has_seq(e, s) && s >= rpt {
            let w = choose|w: int| 0 <= w < e.len() && (#[trigger] e[w]).0 == s;
            assert(r[w - k] == e[w]);
        }
        if peer_has_seq(r, s) {
            let w = choose|w: int| 0 <= w < r.len() && (#[trigger] r[w]).0 == s;
            assert(r[w] == e[w + k]);
        }
    }
    assert forall|x: Seq<u8>| #[trigger] peer_has_cid(r, x) implies peer_has_cid(e, x) by {
        let w = choose|w: int| 0 <= w < r.len() && (#[trigger] r[w]).1@ == x;
        assert(r[w] == e[w + k]);
    }
    assert forall|s: u64| #[trigger] peer_used(r, s) <==> peer_used(e, s) && s >= rpt by {
        if peer_used(e, s) && s >= rpt {
            let w = choose|w: int| 0 <= w < e.len() && (#[trigger] e[w]).0 == s && e[w].3;
            assert(r[w - k] == e[w]);
        }
        if peer_used(r, s) {
            let w = choose|w: int| 0 <= w < r.len() && (#[trigger] r[w]).0 == s && r[w].3;
            assert(r[w] == e[w + k]);
        }
    }
    if peer_clash(r, seq, c, t) {
        let w = choose|w: int| 0 <= w < r.len() && clash_at(#[trigger] r[w], seq, c, t);
        assert(r[w] == e[w + k]);
    }
    if k == 0 {
        assert(r =~= e);
    }
}

/// `evict_cid`'s bound: each entry's CID compared (its length, then its bytes) and its used mark read, then the entry.
pub open spec fn c_evict_cid() -> nat {
    PEER_CID_CAP as nat * (MAX_CID_LEN as nat + 2) + c_evict_entry()
}

/// `evict_entry`'s bound: the ring shifted down, the CID's bytes freed, and `EvictedCids::retire`.
pub open spec fn c_evict_entry() -> nat {
    PEER_CID_CAP as nat + 1 + crate::cid_evict::c_retire()
}

/// The entry with a later sequence number than the evicted `seq` stays when those below `rpt` go.
proof fn lemma_above_kept(p: PeerCids, k: int, rpt: u64, seq: u64)
    requires
        p.wf(),
        p.evicted(seq),
        p.largest_rpt < rpt <= seq,
        0 <= k <= p.active@.len(),
        forall|j: int| 0 <= j < k ==> (#[trigger] p.active@[j]).0 < rpt,
    ensures
        p.active@.skip(k).len() >= 1,
{
    reveal(ev_ok);
    assert(p.ev.gone_spec(seq));
    let i = choose|i: int| 0 <= i < p.active@.len() && (#[trigger] p.active@[i]).0 > seq;
    assert(i >= k);
}

/// Entry `i` of `e` is `c`'s, one after it has a later sequence number, and another is used.
pub open spec fn evictable_at(e: Seq<PeerEntry>, i: int, c: Seq<u8>) -> bool {
    &&& 0 <= i < e.len() - 1
    &&& e[i].1@ == c
    &&& exists|j: int| 0 <= j < e.len() && j != i && (#[trigger] e[j]).3
}

/// No NEW_CONNECTION_ID waits in `l`'s queue, and no RETIRE_CONNECTION_ID that may go in `p`'s (`retires_clear`).
#[verifier::opaque]
pub open spec fn cids_clear(l: LocalCids, p: PeerCids) -> bool {
    l.pending_spec().len() == 0 && p.retires_clear()
}

/// `n` is `o` with every CID below the increased Retire Prior To `rpt` retired.
pub open spec fn cids_raised(o: PeerCids, n: PeerCids, rpt: u64) -> bool {
    &&& n.largest_rpt_spec() == rpt
    &&& n.zero_len_spec() == o.zero_len_spec()
    &&& n.entries().len() <= o.entries().len()
    &&& n.retire_pending_spec() == o.retire_pending_spec() + seq_range(o.largest_rpt_spec(), rpt)
    &&& n.retire_unacked_spec() == o.retire_unacked_spec()
    &&& n.received_cids() == o.received_cids()
    &&& forall|s: u64| #[trigger] peer_has_seq(n.entries(), s) <==> peer_has_seq(o.entries(), s) && s >= rpt
}

/// `n` is `o` with the active CID `c` retired with its path: gone from the active ones, a RETIRE_CONNECTION_ID owed for
/// it, everything the peer's own Retire Prior To counts as it was.
pub open spec fn cid_evicted(o: PeerCids, n: PeerCids, c: Seq<u8>) -> bool {
    &&& exists|i: int| #[trigger] evictable_at(o.entries(), i, c) && n.entries() == o.entries().remove(i)
        && n.evict_pending_spec() == o.evict_pending_spec().push(o.entries()[i].0)
        && forall|s: u64| #[trigger] n.evicted(s) == (o.evicted(s) || s == o.entries()[i].0)
    &&& n.evict_unacked_spec() == o.evict_unacked_spec()
    &&& n.retire_pending_spec() == o.retire_pending_spec()
    &&& n.retire_unacked_spec() == o.retire_unacked_spec()
    &&& n.largest_rpt_spec() == o.largest_rpt_spec()
    &&& n.received_cids() == o.received_cids()
    &&& n.acked() == o.acked()
    &&& n.zero_len_spec() == o.zero_len_spec()
    &&& peer_has_seq(n.entries(), o.current_spec()) ==> n.current_spec() == o.current_spec()
}

/// `e` without entry `i`: every other sequence number, CID and used mark, in order.
#[verifier::spinoff_prover]
proof fn lemma_removed_entries(e: Seq<PeerEntry>, i: int, r: Seq<PeerEntry>)
    requires
        peer_sorted(e),
        0 <= i < e.len(),
        r == e.remove(i),
    ensures
        forall|x: int| 0 <= x < r.len() ==> #[trigger] r[x] == e[if x < i { x } else { x + 1 }],
        peer_sorted(r),
        forall|s: u64| #[trigger] peer_has_seq(r, s) <==> peer_has_seq(e, s) && s != e[i].0,
        forall|s: u64| #[trigger] peer_used(r, s) <==> peer_used(e, s) && s != e[i].0,
        forall|s: u64| #[trigger] seq_above(r, s) <== seq_above(e, s) && i < e.len() - 1,
{
    let v = e[i].0;
    assert forall|x: int| 0 <= x < r.len() implies #[trigger] r[x] == e[if x < i { x } else { x + 1 }] by {}
    assert forall|s: u64| #[trigger] peer_has_seq(r, s) <==> peer_has_seq(e, s) && s != v by {
        if peer_has_seq(e, s) && s != v {
            let x = choose|x: int| 0 <= x < e.len() && (#[trigger] e[x]).0 == s;
            assert(r[if x < i { x } else { x - 1 }] == e[x]);
        }
        if peer_has_seq(r, s) {
            let x = choose|x: int| 0 <= x < r.len() && (#[trigger] r[x]).0 == s;
            assert(e[if x < i { x } else { x + 1 }].0 == s);
        }
    }
    assert forall|s: u64| #[trigger] peer_used(r, s) <==> peer_used(e, s) && s != v by {
        if peer_used(e, s) && s != v {
            let x = choose|x: int| 0 <= x < e.len() && (#[trigger] e[x]).0 == s && e[x].3;
            assert(r[if x < i { x } else { x - 1 }] == e[x]);
        }
        if peer_used(r, s) {
            let x = choose|x: int| 0 <= x < r.len() && (#[trigger] r[x]).0 == s && r[x].3;
            assert(e[if x < i { x } else { x + 1 }] == r[x]);
        }
    }
    assert forall|s: u64| seq_above(e, s) && i < e.len() - 1 implies #[trigger] seq_above(r, s) by {
        let x = choose|x: int| 0 <= x < e.len() && (#[trigger] e[x]).0 > s;
        let l = e.len() - 1;
        assert(r[l - 1] == e[l]);
        assert(x == l || e[x].0 < e[l].0);
    }
}

/// `evict_cid`'s step keeps `wf`.
#[verifier::spinoff_prover]
proof fn lemma_evict_wf(o: PeerCids, n: PeerCids, i: int, j: int)
    requires
        o.wf(),
        0 <= i < o.active@.len() - 1,
        0 <= j < o.active@.len(),
        j != i,
        o.active@[j].3,
        n.rings_ok(),
        n.ev.wf(),
        ev_known(n.ev, n.received@),
        n.ev.pending_spec() == o.ev.pending_spec().push(o.active@[i].0),
        n.ev.unacked_spec() == o.ev.unacked_spec(),
        n.active@ == o.active@.remove(i),
        forall|s: u64| #[trigger] n.ev.gone_spec(s) == (o.ev.gone_spec(s) || s == o.active@[i].0),
        n.current == if o.current == o.active@[i].0 { o.active@[j].0 } else { o.current },
        n.largest_rpt == o.largest_rpt,
        n.retire_again == o.retire_again,
        n.retire_next == o.retire_next,
        n.retire_unacked == o.retire_unacked,
        n.received == o.received,
        n.acked == o.acked,
        n.zero_len == o.zero_len,
    ensures
        n.wf(),
        cid_evicted(o, n, o.active@[i].1@),
        entries_survive(o.entries(), n.entries()),
        cids_step(o.entries(), o.received_cids(), n.entries(), n.received_cids()),
{
    hide(peer_has_seq);
    hide(peer_used);
    hide(seq_above);
    let (e0, e1) = (o.active@, n.active@);
    let v = e0[i].0;
    lemma_removed_entries(e0, i, e1);
    assert(peer_has_seq(e0, v) && peer_used(e0, e0[j].0)) by { reveal(peer_has_seq); reveal(peer_used); }
    assert(e0[j].0 != v);
    assert(ev_ok(e1, n.ev, n.largest_rpt)) by {
        reveal(ev_ok);
        assert(seq_above(e0, v)) by {
            reveal(seq_above);
            assert(e0[i + 1].0 > v);
        }
        assert(ev_past(n.ev, n.largest_rpt)) by {
            let (p, q) = (o.ev.pending_spec(), n.ev.pending_spec());
            assert forall|x: int| 0 <= x < q.len() implies (#[trigger] q[x]) < n.largest_rpt || n.ev.gone_spec(q[x]) by {
                assert(x == p.len() || q[x] == p[x]);
            }
        }
        assert forall|s: u64| #[trigger] n.ev.gone_spec(s) && s >= n.largest_rpt implies !peer_has_seq(e1, s) && seq_above(e1, s) by {
            if s != v {
                assert(o.ev.gone_spec(s));
            }
        }
    }
    assert(peer_distinct(e1) && peer_shape(e1, n.largest_rpt));
    assert forall|x: u64| x < n.largest_rpt implies #[trigger] n.retired(x) by {
        assert(o.retired(x));
    }
    assert(n.ev.gone_spec(v));
    assert forall|s: u64| #[trigger] n.received@.dom().contains(s) implies peer_has_seq(e1, s) || n.retire_pending_spec().contains(s)
        || n.retire_unacked@.contains(s) || n.acked@.contains(s) || n.ev.gone_spec(s) by {
        assert(o.received@.dom().contains(s));
    }
    assert(evictable_at(e0, i, e0[i].1@));
    assert forall|s: u64| #[trigger] n.evicted(s) == (o.evicted(s) || s == e0[i].0) by {
        assert(n.ev.gone_spec(s) == (o.ev.gone_spec(s) || s == e0[i].0));
    }
    assert(evictable_at(o.entries(), i, e0[i].1@));
    assert(n.entries() == o.entries().remove(i));
    assert(n.evict_pending_spec() == o.evict_pending_spec().push(o.entries()[i].0));
    assert(n.evict_unacked_spec() == o.evict_unacked_spec());
    assert(!peer_has_seq(n.entries(), e0[i].0));
    assert(peer_has_seq(n.entries(), o.current_spec()) ==> n.current_spec() == o.current_spec());
    assert(cid_evicted(o, n, e0[i].1@));
    assert forall|s: u64|
        #![trigger peer_used(e0, s)]
        #![trigger peer_used(n.active@, s)]
        peer_used(e0, s) && peer_has_seq(n.active@, s) implies peer_used(n.active@, s) by {
        assert(s != e0[i].0);
    }
    assert forall|k: int| 0 <= k < n.active@.len() implies e0.contains(#[trigger] n.active@[k]) by {
        assert(n.active@[k] == e0[if k < i { k } else { k + 1 }]);
    }
    lemma_went_fewer(e0, n.active@);
    lemma_entries_fewer(o, n);
}

/// No entry is new and the CIDs received are the same: every entry left is as it was, used marks kept.
proof fn lemma_entries_fewer(o: PeerCids, n: PeerCids)
    requires
        o.wf(),
        n.wf(),
        n.received@ == o.received@,
        forall|s: u64| #[trigger] peer_has_seq(n.active@, s) ==> peer_has_seq(o.active@, s),
        forall|s: u64|
            #![trigger peer_used(o.active@, s)]
            #![trigger peer_used(n.active@, s)]
            peer_used(o.active@, s) && peer_has_seq(n.active@, s) ==> peer_used(n.active@, s),
        went_kept(o.active@, n.active@),
    ensures
        entries_survive(o.active@, n.active@),
        cids_step(o.active@, o.received@, n.active@, n.received@),
{
    let (e0, e1) = (o.active@, n.active@);
    // Any entry left was `o`'s, so it stands as an exact repeat of itself.
    let s = e1[0].0;
    assert(peer_has_seq(e1, s));
    lemma_cids_step(o, n, s);
    assert forall|i: int, j: int| 0 <= i < e0.len() && 0 <= j < e1.len() implies {
        &&& (#[trigger] e0[i]).0 == (#[trigger] e1[j]).0 ==> e1[j].1@ == e0[i].1@ && (e0[i].3 ==> e1[j].3)
        &&& e0[i].1@ == e1[j].1@ ==> e0[i].0 == e1[j].0
    } by {
        assert(peer_has_seq(e1, e1[j].0));
        let x = choose|x: int| 0 <= x < e0.len() && (#[trigger] e0[x]).0 == e1[j].0;
        assert(o.received@[e0[x].0] == (e0[x].1@, e0[x].2));
        assert(n.received@[e1[j].0] == (e1[j].1@, e1[j].2));
        if e0[i].0 == e1[j].0 {
            assert(i == x);
            if e0[i].3 {
                assert(peer_used(e0, e0[i].0));
                let w = choose|w: int| 0 <= w < e1.len() && (#[trigger] e1[w]).0 == e0[i].0 && e1[w].3;
                assert(w == j);
            }
        }
        if e0[i].1@ == e1[j].1@ {
            o.lemma_one_cid(i, x);
        }
    }
}

proof fn lemma_count_removed(e: Seq<PeerEntry>, i: int, rpt: u64)
    requires
        0 <= i < e.len(),
    ensures
        count_below(e, rpt) == count_below(e.remove(i), rpt) + if e[i].0 < rpt { 1nat } else { 0nat },
    decreases e.len(),
{
    let r = e.remove(i);
    if i == e.len() - 1 {
        assert(r =~= e.drop_last());
    } else {
        lemma_count_removed(e.drop_last(), i, rpt);
        assert(r.drop_last() =~= e.drop_last().remove(i));
        assert(r.last() == e.last());
    }
}

/// Every NEW_CONNECTION_ID `o` takes within its limits, `n` takes too. We close the connection on one past them, so
/// without this whoever can force evictions (an on-path attacker with spoofed addresses) could make us close.
pub open spec fn rpt_room_kept(o: PeerCids, n: PeerCids) -> bool {
    &&& forall|seq: u64, rpt: u64, limit: u64| #[trigger] n.cid_limit_hit(seq, rpt, limit) ==> o.cid_limit_hit(seq, rpt, limit)
}

/// An eviction takes none of the room the peer's Retire Prior To needs.
pub proof fn lemma_evicted_room(o: PeerCids, n: PeerCids, c: Seq<u8>)
    requires
        cid_evicted(o, n, c),
    ensures
        rpt_room_kept(o, n),
{
    let e = o.entries();
    let i = choose|i: int| #[trigger] evictable_at(e, i, c) && n.entries() == e.remove(i)
        && n.evict_pending_spec() == o.evict_pending_spec().push(e[i].0)
        && forall|s: u64| #[trigger] n.evicted(s) == (o.evicted(s) || s == e[i].0);
    assert forall|seq: u64, rpt: u64, limit: u64| #[trigger] n.cid_limit_hit(seq, rpt, limit) implies o.cid_limit_hit(seq, rpt, limit) by {
        lemma_count_removed(e, i, rpt);
        assert(n.evicted(seq) == (o.evicted(seq) || seq == e[i].0));
    }
}

/// `sat_conn_evicts`' connection IDs from the peer: 0, in use, then `cid`, which an evicted path used, and a later one.
#[cfg(verus_keep_ghost)]
pub fn sat_peer_cids(cid: &[u8; 1]) -> (r: PeerCids)
    requires
        cid@[0] == 1,
    ensures
        r.wf(),
        r.evict_fits(cid@),
        r.entries().len() == 3,
{
    let c0 = [0u8; 1];
    let c2 = [2u8; 1];
    let mut active: SmallQ<PeerEntry> = SmallQ::new(PEER_CID_CAP as usize);
    active.push((0u64, slice_to_vec(c0.as_slice()), None, true, 0));
    active.push((1u64, slice_to_vec(cid.as_slice()), Some([1u8; 16]), true, 1));
    active.push((2u64, slice_to_vec(c2.as_slice()), Some([2u8; 16]), false, 0));
    let ghost e = active@;
    let r = PeerCids {
        zero_len: false,
        active,
        current: 0,
        largest_rpt: 0,
        retire_again: SmallQ::new(2 * PEER_CID_CAP as usize + 1),
        retire_next: 0,
        retire_unacked: CapVec::new(RETIRE_SLOTS),
        ev: EvictedCids::new(),
        received: Ghost(Map::empty().insert(0u64, (e[0].1@, e[0].2)).insert(1u64, (e[1].1@, e[1].2)).insert(2u64, (e[2].1@, e[2].2))),
        acked: Ghost(Set::empty()),
    };
    proof {
        reveal(rings_of);
        reveal(ev_ok);
        assert(r.retire_pending_spec().len() == 0) by { reveal(owed_of); }
        assert(c0@[0] == 0 && c2@[0] == 2);
        assert(e[1].2->0@[0] == 1 && e[2].2->0@[0] == 2);
        assert(e[0].0 == 0 && e[0].3 && e[1].0 == 1 && e[2].0 == 2);
        assert(peer_has_seq(e, 0) && peer_has_seq(e, 1) && peer_has_seq(e, 2));
        assert(evictable_at(r.entries(), 1, cid@)) by {
            assert(r.entries()[0].3);
        }
    }
    r
}

/// `ev_ok` when the first `k` entries, all below the raised `rpt1`, go and the ranges below it are pruned.
proof fn lemma_ev_skip(e: Seq<PeerEntry>, ev0: EvictedCids, rpt0: u64, k: int, ev1: EvictedCids, rpt1: u64)
    requires
        ev_ok(e, ev0, rpt0),
        ev1.wf(),
        rpt0 <= rpt1,
        ev1.pending_spec() == ev0.pending_spec() && ev1.unacked_spec() == ev0.unacked_spec(),
        0 <= k <= e.len(),
        forall|j: int| 0 <= j < k ==> (#[trigger] e[j]).0 < rpt1,
        forall|s: u64| s >= rpt1 ==> #[trigger] ev1.gone_spec(s) == ev0.gone_spec(s),
    ensures
        ev_ok(e.skip(k), ev1, rpt1),
{
    reveal(ev_ok);
    let r = e.skip(k);
    assert forall|s: u64| #[trigger] ev1.gone_spec(s) && s >= rpt1 implies !peer_has_seq(r, s) && seq_above(r, s) by {
        assert(ev0.gone_spec(s));
        let i = choose|i: int| 0 <= i < e.len() && (#[trigger] e[i]).0 > s;
        assert(r[i - k] == e[i]);
        if peer_has_seq(r, s) {
            let w = choose|w: int| 0 <= w < r.len() && (#[trigger] r[w]).0 == s;
            assert(e[w + k].0 == s);
        }
    }
}

/// `ev_ok` when `x`, not an evicted CID, is inserted.
proof fn lemma_ev_insert(e: Seq<PeerEntry>, pos: int, x: PeerEntry, ev: EvictedCids, rpt: u64)
    requires
        ev_ok(e, ev, rpt),
        0 <= pos <= e.len(),
        !ev.gone_spec(x.0),
        x.0 <= VARINT_MAX,
    ensures
        ev_ok(e.insert(pos, x), ev, rpt),
{
    reveal(ev_ok);
    let r = e.insert(pos, x);
    lemma_insert_index(e, pos, x);
    assert forall|s: u64| #[trigger] ev.gone_spec(s) && s >= rpt implies !peer_has_seq(r, s) && seq_above(r, s) by {
        let i = choose|i: int| 0 <= i < e.len() && (#[trigger] e[i]).0 > s;
        assert(r[if i < pos { i } else { i + 1 }] == e[i]);
        if peer_has_seq(r, s) {
            let w = choose|w: int| 0 <= w < r.len() && (#[trigger] r[w]).0 == s;
            if w != pos {
                assert(e[if w < pos { w } else { w - 1 }].0 == s);
            }
        }
    }
}

/// `ev_ok` reads the sequence numbers alone.
proof fn lemma_ev_same(a: Seq<PeerEntry>, b: Seq<PeerEntry>, ev: EvictedCids, rpt: u64)
    requires
        ev_ok(a, ev, rpt),
        b.len() == a.len(),
        forall|i: int| 0 <= i < a.len() ==> (#[trigger] b[i]).0 == a[i].0,
    ensures
        ev_ok(b, ev, rpt),
{
    reveal(ev_ok);
    assert forall|s: u64| #[trigger] ev.gone_spec(s) && s >= rpt implies !peer_has_seq(b, s) && seq_above(b, s) by {
        let i = choose|i: int| 0 <= i < a.len() && (#[trigger] a[i]).0 > s;
        assert(b[i].0 > s);
        if peer_has_seq(b, s) {
            let w = choose|w: int| 0 <= w < b.len() && (#[trigger] b[w]).0 == s;
            assert(a[w].0 == s);
        }
    }
}

proof fn lemma_ev_kept_same(o: PeerCids, m: PeerCids, n: PeerCids)
    requires
        ev_kept(o, m),
        n.ev == m.ev,
        n.largest_rpt == m.largest_rpt,
    ensures
        ev_kept(o, n),
{
    assert forall|s: u64| s >= n.largest_rpt_spec() implies #[trigger] n.evicted(s) == o.evicted(s) by {
        assert(m.evicted(s) == o.evicted(s));
    }
}

/// The evicted CIDs' RETIRE_CONNECTION_IDs moved, and nothing else.
proof fn lemma_ev_moved(o: PeerCids, n: PeerCids)
    requires
        o.wf(),
        n == (PeerCids { ev: n.ev, ..o }),
        n.ev.wf(),
        ev_known(n.ev, n.received@),
        ev_past(n.ev, n.largest_rpt),
        forall|s: u64| #[trigger] n.ev.gone_spec(s) == o.ev.gone_spec(s),
    ensures
        n.wf(),
{
    reveal(ev_ok);
    assert forall|x: u64| x < n.largest_rpt implies #[trigger] n.retired(x) by {
        assert(o.retired(x));
    }
}

/// The index of the entry with CID `cid`.
fn find_cid(v: &SmallQ<PeerEntry>, cid: &[u8]) -> (r: Option<usize>)
    requires
        v.wf(),
    ensures
        r matches Some(i) ==> i < v@.len() && v@[i as int].1@ == cid@,
        r is None ==> forall|i: int| !#[trigger] evictable_at(v@, i, cid@),
{
    let mut i: usize = 0;
    while i < v.len()
        invariant
            v.wf(),
            i <= v@.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] v@[j]).1@ != cid@,
        decreases v@.len() - i,
    {
        if eq_bytes(v.get(i).1.as_slice(), cid) {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// The first used entry but `i`.
fn other_used(v: &SmallQ<PeerEntry>, i: usize) -> (r: Option<usize>)
    requires
        v.wf(),
    ensures
        r matches Some(j) ==> j < v@.len() && j != i && v@[j as int].3,
        r is None ==> forall|j: int| 0 <= j < v@.len() && j != i ==> !(#[trigger] v@[j]).3,
{
    let mut j: usize = 0;
    while j < v.len()
        invariant
            v.wf(),
            j <= v@.len(),
            forall|x: int| 0 <= x < j && x != i ==> !(#[trigger] v@[x]).3,
        decreases v@.len() - j,
    {
        if j != i && v.get(j).3 {
            return Some(j);
        }
        j += 1;
    }
    None
}

/// The exact repeat of a CID stays when the entries below `rpt` go.
proof fn lemma_same_kept(e: Seq<PeerEntry>, k: int, rpt: u64, seq: u64, c: Seq<u8>, t: Seq<u8>)
    requires
        0 <= k <= e.len(),
        forall|j: int| 0 <= j < k ==> (#[trigger] e[j]).0 < rpt,
        rpt <= seq,
        peer_same(e, seq, c, t),
    ensures
        e.skip(k).len() >= 1,
        peer_same(e.skip(k), seq, c, t),
{
    let w = choose|w: int| 0 <= w < e.len() && same_at(#[trigger] e[w], seq, c, t);
    assert(w >= k);
    assert(e.skip(k)[w - k] == e[w]);
}

/// Used marks do not change what CID an entry is.
proof fn lemma_same_marked(a: Seq<PeerEntry>, b: Seq<PeerEntry>, seq: u64, c: Seq<u8>, t: Seq<u8>)
    requires
        b.len() == a.len(),
        forall|i: int| 0 <= i < b.len() ==> (#[trigger] b[i]).0 == a[i].0 && b[i].1 == a[i].1 && b[i].2 == a[i].2,
        peer_same(a, seq, c, t),
    ensures
        peer_same(b, seq, c, t),
{
    let w = choose|w: int| 0 <= w < a.len() && same_at(#[trigger] a[w], seq, c, t);
    assert(same_at(b[w], seq, c, t));
}

/// The entries of `e.insert(pos, x)`, by index.
proof fn lemma_insert_index(e: Seq<PeerEntry>, pos: int, x: PeerEntry)
    requires
        0 <= pos <= e.len(),
    ensures
        e.insert(pos, x).len() == e.len() + 1,
        forall|j: int|
            0 <= j < e.insert(pos, x).len() ==> #[trigger] e.insert(pos, x)[j] == if j < pos {
                e[j]
            } else if j == pos {
                x
            } else {
                e[j - 1]
            },
{
}

/// Inserting `x` at its sorted position keeps the sequence numbers ascending.
proof fn lemma_insert_sorted(e: Seq<PeerEntry>, pos: int, x: PeerEntry)
    requires
        0 <= pos <= e.len(),
        peer_sorted(e),
        forall|j: int| 0 <= j < pos ==> (#[trigger] e[j]).0 < x.0,
        pos < e.len() ==> e[pos].0 > x.0,
    ensures
        peer_sorted(e.insert(pos, x)),
{
    let r = e.insert(pos, x);
    lemma_insert_index(e, pos, x);
    assert forall|i: int, j: int| 0 <= i < j < r.len() implies (#[trigger] r[i]).0 < (
    #[trigger] r[j]).0 by {
        if i < pos && j == pos {
        } else if i < pos && j > pos {
            assert(e[i].0 < x.0);
            if j - 1 > pos {
                assert(e[pos].0 < e[j - 1].0);
            }
        } else if i == pos {
            if j - 1 > pos {
                assert(e[pos].0 < e[j - 1].0);
            }
        } else if j < pos {
        } else {
            assert(e[i - 1].0 < e[j - 1].0);
        }
    }
}

/// Inserting an entry that clashes with none keeps CIDs and tokens distinct.
proof fn lemma_insert_distinct(e: Seq<PeerEntry>, pos: int, x: PeerEntry, c: Seq<u8>, t: Seq<u8>)
    requires
        0 <= pos <= e.len(),
        peer_distinct(e),
        !peer_has_seq(e, x.0),
        !peer_clash(e, x.0, c, t),
        x.1@ == c && tok_is(x.2, t),
    ensures
        peer_distinct(e.insert(pos, x)),
{
    let r = e.insert(pos, x);
    lemma_insert_index(e, pos, x);
    assert forall|i: int, j: int| 0 <= i < j < r.len() implies (#[trigger] r[i]).1@ != (
    #[trigger] r[j]).1@ && !(r[i].2 matches Some(z) && tok_is(r[j].2, z@)) by {
        if i == pos {
            assert(!clash_at(e[j - 1], x.0, c, t));
            assert(e[j - 1].0 != x.0);
        } else if j == pos {
            assert(!clash_at(e[i], x.0, c, t));
            assert(e[i].0 != x.0);
        } else {
            let io = if i < pos { i } else { i - 1 };
            let jo = if j < pos { j } else { j - 1 };
            assert(r[i] == e[io] && r[j] == e[jo]);
            assert(io < jo);
        }
    }
}

/// Inserting `x` adds exactly its sequence number and CID, and no used mark (`x` is unused).
proof fn lemma_insert_members(e: Seq<PeerEntry>, pos: int, x: PeerEntry)
    requires
        0 <= pos <= e.len(),
        !x.3,
        !peer_has_seq(e, x.0),
    ensures
        forall|s: u64| #[trigger] peer_has_seq(e.insert(pos, x), s) <==> peer_has_seq(e, s) || s == x.0,
        forall|y: Seq<u8>| #[trigger] peer_has_cid(e.insert(pos, x), y) <==> peer_has_cid(e, y) || y == x.1@,
        forall|s: u64| #[trigger] peer_used(e.insert(pos, x), s) <==> peer_used(e, s),
{
    let r = e.insert(pos, x);
    lemma_insert_index(e, pos, x);
    assert forall|s: u64| #[trigger] peer_has_seq(r, s) <==> peer_has_seq(e, s) || s == x.0 by {
        if peer_has_seq(e, s) {
            let w = choose|w: int| 0 <= w < e.len() && (#[trigger] e[w]).0 == s;
            let wn = if w < pos { w } else { w + 1 };
            assert(r[wn] == e[w]);
        }
        if s == x.0 {
            assert(r[pos].0 == s);
        }
        if peer_has_seq(r, s) {
            let w = choose|w: int| 0 <= w < r.len() && (#[trigger] r[w]).0 == s;
            if w != pos {
                let wo = if w < pos { w } else { w - 1 };
                assert(r[w] == e[wo]);
            }
        }
    }
    assert forall|y: Seq<u8>| #[trigger] peer_has_cid(r, y) <==> peer_has_cid(e, y) || y == x.1@ by {
        if peer_has_cid(e, y) {
            let w = choose|w: int| 0 <= w < e.len() && (#[trigger] e[w]).1@ == y;
            let wn = if w < pos { w } else { w + 1 };
            assert(r[wn] == e[w]);
        }
        if y == x.1@ {
            assert(r[pos].1@ == y);
        }
        if peer_has_cid(r, y) {
            let w = choose|w: int| 0 <= w < r.len() && (#[trigger] r[w]).1@ == y;
            if w != pos {
                let wo = if w < pos { w } else { w - 1 };
                assert(r[w] == e[wo]);
            }
        }
    }
    assert forall|s: u64| #[trigger] peer_used(r, s) <==> peer_used(e, s) by {
        if peer_used(e, s) {
            let w = choose|w: int| 0 <= w < e.len() && (#[trigger] e[w]).0 == s && e[w].3;
            let wn = if w < pos { w } else { w + 1 };
            assert(r[wn] == e[w]);
        }
        if peer_used(r, s) {
            let w = choose|w: int| 0 <= w < r.len() && (#[trigger] r[w]).0 == s && r[w].3;
            assert(w != pos);
            let wo = if w < pos { w } else { w - 1 };
            assert(r[w] == e[wo]);
        }
    }
}

/// Marking entry `i` of `a` used (`b`) keeps `wf_parts`.
proof fn lemma_mark_parts(a: PeerCids, b: PeerCids, i: int)
    requires
        a.wf_parts(),
        0 <= i < a.active@.len(),
        b.active@ == a.active@.update(i, (a.active@[i].0, a.active@[i].1, a.active@[i].2, true, a.active@[i].4)),
        b.rings_ok(),
        b.largest_rpt == a.largest_rpt,
        b.zero_len == a.zero_len,
        b.retire_again == a.retire_again,
        b.retire_next == a.retire_next,
        b.retire_unacked == a.retire_unacked,
        b.received == a.received,
        b.acked == a.acked,
        b.ev == a.ev,
    ensures
        b.wf_parts(),
{
    lemma_update_used(a.active@, i, a.largest_rpt);
    lemma_used_after_mark(a.active@, i);
    let e = b.active@;
    lemma_ev_same(a.active@, e, a.ev, a.largest_rpt);
    assert forall|x: u64| x < b.largest_rpt implies #[trigger] b.retired(x) by {
        assert(a.retired(x));
    }
    assert forall|j: int| 0 <= j < e.len() implies b.received@.dom().contains((#[trigger] e[j]).0)
        && b.received@[e[j].0] == (e[j].1@, e[j].2) by {
        assert(e[j].0 == a.active@[j].0 && e[j].1 == a.active@[j].1 && e[j].2 == a.active@[j].2);
    }
}

/// Marking entry `i` used keeps the sorted, distinct and shape invariants.
proof fn lemma_update_used(e: Seq<PeerEntry>, i: int, lrpt: u64)
    requires
        0 <= i < e.len(),
    ensures
        peer_sorted(e) ==> peer_sorted(e.update(i, (e[i].0, e[i].1, e[i].2, true, e[i].4))),
        peer_distinct(e) ==> peer_distinct(e.update(i, (e[i].0, e[i].1, e[i].2, true, e[i].4))),
        peer_shape(e, lrpt) ==> peer_shape(e.update(i, (e[i].0, e[i].1, e[i].2, true, e[i].4)), lrpt),
        forall|j: int|
            0 <= j < e.len() ==> (#[trigger] e.update(i, (e[i].0, e[i].1, e[i].2, true, e[i].4))[j]).0
                == e[j].0 && e.update(i, (e[i].0, e[i].1, e[i].2, true, e[i].4))[j].1 == e[j].1 && e.update(
                i,
                (e[i].0, e[i].1, e[i].2, true, e[i].4),
            )[j].2 == e[j].2,
{
    let r = e.update(i, (e[i].0, e[i].1, e[i].2, true, e[i].4));
    assert forall|j: int| 0 <= j < e.len() implies (#[trigger] r[j]).0 == e[j].0 && r[j].1
        == e[j].1 && r[j].2 == e[j].2 by {}
}

/// After marking entry `i` used: the same sequence numbers and CIDs, and exactly one more
/// used sequence number.
proof fn lemma_used_after_mark(e: Seq<PeerEntry>, i: int)
    requires
        0 <= i < e.len(),
    ensures
        forall|s: u64| #[trigger]
            peer_has_seq(e.update(i, (e[i].0, e[i].1, e[i].2, true, e[i].4)), s) <==> peer_has_seq(e, s),
        forall|c: Seq<u8>| #[trigger]
            peer_has_cid(e.update(i, (e[i].0, e[i].1, e[i].2, true, e[i].4)), c) <==> peer_has_cid(e, c),
        forall|s: u64| #[trigger]
            peer_used(e.update(i, (e[i].0, e[i].1, e[i].2, true, e[i].4)), s) <==> peer_used(e, s) || s
                == e[i].0,
{
    let r = e.update(i, (e[i].0, e[i].1, e[i].2, true, e[i].4));
    assert forall|s: u64| #[trigger] peer_has_seq(r, s) <==> peer_has_seq(e, s) by {
        if peer_has_seq(e, s) {
            let w = choose|w: int| 0 <= w < e.len() && (#[trigger] e[w]).0 == s;
            assert(r[w].0 == s);
        }
        if peer_has_seq(r, s) {
            let w = choose|w: int| 0 <= w < r.len() && (#[trigger] r[w]).0 == s;
            assert(e[w].0 == s);
        }
    }
    assert forall|c: Seq<u8>| #[trigger] peer_has_cid(r, c) <==> peer_has_cid(e, c) by {
        if peer_has_cid(e, c) {
            let w = choose|w: int| 0 <= w < e.len() && (#[trigger] e[w]).1@ == c;
            assert(r[w].1 == e[w].1);
        }
        if peer_has_cid(r, c) {
            let w = choose|w: int| 0 <= w < r.len() && (#[trigger] r[w]).1@ == c;
            assert(r[w].1 == e[w].1);
        }
    }
    assert forall|s: u64| #[trigger] peer_used(r, s) <==> peer_used(e, s) || s == e[i].0 by {
        if peer_used(e, s) {
            let w = choose|w: int| 0 <= w < e.len() && (#[trigger] e[w]).0 == s && e[w].3;
            assert(r[w].0 == s && r[w].3);
        }
        if s == e[i].0 {
            assert(r[i].0 == s && r[i].3);
        }
        if peer_used(r, s) && s != e[i].0 {
            let w = choose|w: int| 0 <= w < r.len() && (#[trigger] r[w]).0 == s && r[w].3;
            assert(w != i);
            assert(r[w] == e[w]);
        }
    }
}

// =============================================================================
// Byte helpers
// =============================================================================

pub(crate) fn eq_bytes(a: &[u8], b: &[u8]) -> (r: bool)
    ensures
        r == (a@ == b@),
{
    if a.len() != b.len() {
        return false;
    }
    let mut i: usize = 0;
    while i < a.len()
        invariant
            i <= a@.len(),
            a@.len() == b@.len(),
            forall|k: int| 0 <= k < i ==> a@[k] == b@[k],
        decreases a@.len() - i,
    {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    assert(a@ =~= b@);
    true
}

pub(crate) proof fn lemma_or_xor(acc: u8, x: u8, y: u8)
    ensures
        ((acc | (x ^ y)) == 0) <==> (acc == 0 && x == y),
{
    assert(((acc | (x ^ y)) == 0) <==> (acc == 0 && x == y)) by (bit_vector);
}

/// RFC 9000 §10.3.1: whether `tail` is one of the live tokens: entry `i` is `toks[16i..16i + 16]`, live
/// when `live[i] != 0`. Every byte of every entry is compared, live or not, and each verdict is
/// accumulated without a branch or an early exit (a CT root, tools/ct-driver/manifest-parsers.txt).
#[ct::secret(toks, live, tail)]
pub fn reset_scan(toks: &[u8], live: &[u8], tail: &[u8; 16]) -> (r: bool)
    requires
        toks@.len() == 16 * live@.len(),
    ensures
        r == exists|j: int|
            0 <= j < live@.len() && live@[j] != 0 && #[trigger] toks@.subrange(16 * j, 16 * j + 16) == tail@,
{
    let n = live.len();
    let tl = toks.len();
    let mut hit = false;
    let mut i: usize = 0;
    while i < n
        invariant
            toks@.len() == 16 * n,
            tl == toks@.len(),
            n == live@.len(),
            i <= n,
            hit == exists|j: int|
                0 <= j < i && live@[j] != 0 && #[trigger] toks@.subrange(16 * j, 16 * j + 16) == tail@,
        decreases n - i,
    {
        assert(16 * i + 16 <= 16 * n) by (nonlinear_arith)
            requires
                i < n,
        ;
        assert(16 * i + 16 <= tl);
        let eq = ct_eq16_at(toks, 16 * i, tail);
        let ghost h0 = hit;
        hit = hit | (eq & (live[i] != 0));
        proof {
            if hit && !h0 {
                assert(live@[i as int] != 0 && toks@.subrange(16 * i, 16 * i + 16) == tail@);
            }
        }
        i += 1;
    }
    hit
}

/// `a[off..off + 16] == b`: every byte is read, no early exit.
#[ct::secret(a, b)] #[ct::public(off)]
fn ct_eq16_at(a: &[u8], off: usize, b: &[u8; 16]) -> (r: bool)
    requires
        off + 16 <= a@.len(),
    ensures
        r == (a@.subrange(off as int, off + 16) == b@),
{
    let mut acc: u8 = 0;
    let mut i: usize = 0;
    while i < 16
        invariant
            i <= 16,
            off + 16 <= a@.len(),
            b@.len() == 16,
            (acc == 0) <==> (forall|j: int| 0 <= j < i ==> a@[off + j] == b@[j]),
        decreases 16 - i,
    {
        proof {
            lemma_or_xor(acc, a@[off + i], b@[i as int]);
        }
        acc = acc | (a[off + i] ^ b[i]);
        i += 1;
    }
    if acc == 0 {
        assert(a@.subrange(off as int, off + 16) =~= b@);
    } else {
        let ghost j = choose|j: int| 0 <= j < 16 && a@[off + j] != b@[j];
        assert(a@.subrange(off as int, off + 16)[j] != b@[j]);
    }
    acc == 0
}

fn contains_q(v: &SmallQ<u64>, x: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: bool)
    requires
        v.wf(),
        old(bud).n() >= v@.len(),
    ensures
        final(bud).asked() <= old(bud).asked(),
        old(bud).n() - final(bud).n() <= v@.len(),
        r == v@.contains(x),
{
    index_of_q(v, x, Tracked(bud)).is_some()
}

fn index_of_q(v: &SmallQ<u64>, x: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: Option<usize>)
    requires
        v.wf(),
        old(bud).n() >= v@.len(),
    ensures
        final(bud).asked() <= old(bud).asked(),
        old(bud).n() - final(bud).n() <= v@.len(),
        r matches Some(i) ==> i < v@.len() && v@[i as int] == x,
        r is None ==> !v@.contains(x),
        (r is Some) == v@.contains(x),
{
    let mut i: usize = 0;
    while i < v.len()
        invariant
            bud.asked() <= old(bud).asked(),
            v.wf(),
            i <= v@.len(),
            forall|j: int| 0 <= j < i ==> v@[j] != x,
            old(bud).n() >= v@.len(),
            old(bud).n() - bud.n() == i,
        decreases v@.len() - i,
    {
        tick(Tracked(bud), 1);
        if *v.get(i) == x {
            return Some(i);
        }
        i += 1;
    }
    None
}

fn contains_u64(v: &CapVec<u64>, x: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: bool)
    requires
        v.wf(),
        old(bud).n() >= v@.len(),
    ensures
        final(bud).asked() <= old(bud).asked(),
        old(bud).n() - final(bud).n() <= v@.len(),
        r == v@.contains(x),
{
    index_of_u64(v, x, Tracked(bud)).is_some()
}

pub(crate) fn index_of_u64(v: &CapVec<u64>, x: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: Option<usize>)
    requires
        v.wf(),
        old(bud).n() >= v@.len(),
    ensures
        final(bud).asked() <= old(bud).asked(),
        old(bud).n() - final(bud).n() <= v@.len(),
        r matches Some(i) ==> i < v@.len() && v@[i as int] == x,
        r is None ==> !v@.contains(x),
        (r is Some) == v@.contains(x),
{
    let mut i: usize = 0;
    while i < v.len()
        invariant
            bud.asked() <= old(bud).asked(),
            v.wf(),
            i <= v@.len(),
            forall|j: int| 0 <= j < i ==> v@[j] != x,
            old(bud).n() >= v@.len(),
            old(bud).n() - bud.n() == i,
        decreases v@.len() - i,
    {
        tick(Tracked(bud), 1);
        if *v.index(i) == x {
            return Some(i);
        }
        i += 1;
    }
    None
}

} // verus!
const _: () = assert!(LOCAL_CID_LEN >= 1);

#[cfg(feature = "test-support")]
impl PeerCids {
    /// Test support: the retire lists' allocated capacity. Verus models `Vec` length, not
    /// capacity, so the allocation bound is checked by test only (TRUSTED.md).
    #[doc(hidden)]
    pub fn retire_capacity(&self) -> usize {
        self.retire_again.cap() + self.retire_unacked.capacity()
    }
}

const _: () = assert!(core::mem::size_of::<<LocalEntry as byteq::capvec::Elem>::S>() <= LOCAL_ENTRY_BYTES);
const _: () = assert!(core::mem::size_of::<<([u8; 8], [u8; 16]) as byteq::capvec::Elem>::S>() <= EVER_ENTRY_BYTES);
const _: () = assert!(core::mem::size_of::<byteq::capvec::Slot<PeerEntry>>() <= PEER_ENTRY_BYTES);
